import Aggregate.Circuit.Statement.Fidelity.BoolTop
import Aggregate.Kernel.Proof.Fast.BoolHalf
import Aggregate.Kernel.Proof.Fast.InnerVerifier

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.BoolHalf

open Aggregate.Iop.Fidelity.Fast.Transcript

variable {R : Type} [Add R] [Mul R] [Kernel.Ck R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

export Aggregate.Iop.Fidelity.BoolHalf (ofTop)

def boolean (n lr0 : Nat) (each : Bool) (S : Top.Session R) (links : List (Top.Link R))
    (count : Lc R) (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) : T R (Top.Closed R) :=
  match links with
  | [a, b] => do
    lift (need (a.tau.length == n && b.tau.length == n && S.bind.tau.length == n &&
      S.bind.pJ.length == 13))
    let c ← finish O lb C n (eval 0) (eval 1) (ofTop a) (ofTop b) S.bind.tau S.bind.pJ S.bind.value
      count (if each then none else some S.pub)
    pure ⟨⟨.eq ((c.pt.take 13).drop lr0), .eq (c.pt.drop 13), c.zo ++ c.pt.take lr0, c.v⟩,
      ⟨c.zc, c.pt, c.lam, c.value⟩, c.mv.map fun v => ⟨c.zo, c.zc, v⟩⟩
  | _ => do
    lift (need false)
    pure ⟨⟨.eq [], .eq [], [], []⟩, ⟨[], [], [], []⟩, none⟩

end Aggregate.Iop.Fidelity.Fast.BoolHalf
