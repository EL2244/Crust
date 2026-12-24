import Model.Ideal
import Model.LK.Test
import Model.LK.Slots
/-! Three facts from the laws of the layer. -/
namespace E2E.PB.Alg
open Lean.Grind MM Fields
theorem sums_iff' {s : Nat → Int} (hs : Short s) : (testSum s 0 = 1 ∧ testSum s 1 = 1) ↔ rowL.KeyTest s := LK.testSum_iff hs
theorem slot_of (k : Nat) (a : Nat → FP) : slotL k (Sig.NP.ofCoeffs a).coeff = slotL k a :=
  Sig.sumTo_congr fun j hj => by rw [Sig.NP.coeff_ofCoeffs _ hj]
theorem unslot_slots (n : Nat) (a b : Nat → Nat → FP) :
    unslot (fun k => Sig.sumTo n fun i => slotL k (a i) * slotL ((648 - k) % 648) (b i)) =
      Sig.sumTo n fun i => Sig.NP.ofCoeffs (a i) * (Sig.NP.ofCoeffs (b i)).conj := by
  have h := LK.unslot_mul n (fun _ => 1) (fun i => .ofCoeffs (a i)) fun i => .ofCoeffs (b i)
  have one : ∀ x : Sig.NP FP, Sig.NP.C 1 * x = x := fun x => by rw [show Sig.NP.C (1 : FP) = 1 from rfl]; grind
  simp only [slot_of, one, Semiring.one_mul] at h
  exact h
end E2E.PB.Alg
