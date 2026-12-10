import Lean

/-!
Regression test for https://github.com/leanprover/lean4/issues/16088

`iter n` composes the identity function with itself `2^n` times. Checking
`(iter n).1 x = (iter (n + 0)).1 x` must not reduce both projections to `x`, which takes `2^n`
steps, but compare `iter n` with `iter (n + 0)` first. The terms are built by hand because
elaboration would normalize `n + 0` away.
-/

open Lean

def mkDecls (n : Nat) : Declaration × Declaration := Id.run do
  let nat := mkConst ``Nat
  let u := Level.zero
  let fnType := mkForall `x .default nat nat
  let pairType := mkApp2 (mkConst ``Prod [u, u]) fnType nat
  let pair := fun f => mkApp4 (mkConst ``Prod.mk [u, u]) fnType nat f (mkNatLit 0)
  let first := fun p => mkProj ``Prod 0 p
  let base := pair (mkLambda `x .default nat (mkBVar 0))
  let previous := first (mkBVar 1)
  let step := mkLambda `k .default nat <| mkLambda `prev .default pairType <|
    pair (mkLambda `x .default nat (mkApp previous (mkApp previous (mkBVar 0))))
  let iterName := `Issue16088.iter
  let iter := Declaration.defnDecl {
    name := iterName, levelParams := [], type := mkForall `n .default nat pairType
    value := mkLambda `n .default nat <|
      mkApp4 (mkConst ``Nat.rec [Level.succ u]) (mkLambda `_ .default nat pairType) base step
        (mkBVar 0)
    hints := .regular 1, safety := .safe, all := [iterName] }
  let lhs := mkApp (first (mkApp (mkConst iterName) (mkNatLit n))) (mkBVar 0)
  let nPlus0 := mkApp2 (mkConst ``Nat.add) (mkNatLit n) (mkNatLit 0)
  let rhs := mkApp (first (mkApp (mkConst iterName) nPlus0)) (mkBVar 0)
  let goal := mkApp3 (mkConst ``Eq [Level.succ u]) nat lhs rhs
  let betaLhs := mkApp (mkLambda `unused .default nat (lhs.liftLooseBVars 0 1)) (mkNatLit 0)
  let thmName := `Issue16088.thm
  return (iter, .thmDecl {
    name := thmName, levelParams := []
    type := mkForall `a .default (mkApp (mkConst ``Fin) nPlus0) (mkForall `x .default nat goal)
    value := mkLambda `a .default (mkApp (mkConst ``Fin) (mkNatLit n)) <|
      mkLambda `x .default nat (mkApp2 (mkConst ``Eq.refl [Level.succ u]) nat betaLhs)
    all := [thmName] })

#guard_msgs in
run_meta
  let (iter, thm) := mkDecls 40
  setEnv (← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 iter none)
  setEnv (← ofExceptKernelException <| (← getEnv).addDeclCore 100000 0 thm none)
