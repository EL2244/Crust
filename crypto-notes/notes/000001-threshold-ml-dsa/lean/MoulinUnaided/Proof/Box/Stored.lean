import MoulinUnaided.Whole.KeyWhole
open Common Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def State.Fit (s : State G) (A : Mat) (key : StoredShare) (k : Pair) : Prop := let r := (G.cls key.home).row
  InRange k ∧ Passes r k ∧ Common.image A k = key.T ∧ ∃ tk, OnCurve key.home (whole r k tk) (s.sh key)
def unfit (_ : Unit) (s : State G) : X Bool := do
  let l ← s.stored.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide (∃ of, (∃ x ∈ l, ∃ y ∈ l, x.1.of = of ∧ y.1.of = of ∧ (x.1.rho, x.1.T) ≠ (y.1.rho, y.1.T)) ∨
    ¬ ∃ k, ∀ x ∈ l, x.1.of = of → x.1.run ∈ s.fair → s.Fit x.2 x.1 k))
end MoulinUnaided.Box
