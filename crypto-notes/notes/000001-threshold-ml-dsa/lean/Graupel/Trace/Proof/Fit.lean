import Graupel.Proof.NoiseShapeMain
import Graupel.Trace.Proof.BlockSame
import Graupel.Trace.Proof.FormsAgree
import Graupel.Trace.Proof.FormsFit
/-! # A run has the levels, the counts of special primes and the powers of the list -/
namespace Graupel.Trace
open Graupel.Proof.Noise Graupel.Proof.Noise.Shapes
open Graupel.Proof.Noise.Slots (Env program outputs)

set_option maxRecDepth 100000 in
theorem late : ∀ E, early (steps E) = true := all_of_worst (by decide +kernel)
theorem checked (E : Env) : ∃ S, allFit S (steps E) 0 = true ∧ ends (Shapes.read S) (steps E).length outputs = true ∧
    agree S lines 0 = true := by
  have fit := suited E
  have h := agreed E
  rw [suits, strict_eq] at fit
  rw [agrees, strict_eq, Bool.and_eq_true, Same.reads.2] at h
  exact ⟨_, fit, h⟩
attribute [local irreducible] lines
theorem numbered : Numbered 0 lines := (checked (Classical.arbitrary _)).elim fun _ h => (agree_get _ _ h.2.2).1
theorem fitted : Fitted lines := fun C α G => by
  have e : steps ⟨C, α⟩ = program C α := (Same.reads.1 C α).symm
  have k := late ⟨C, α⟩
  have lt := inside (·.element ⟨C, α⟩) _ _ numbered
  obtain ⟨S, fit, last, same⟩ := checked ⟨C, α⟩
  rw [zero_add, ← steps] at lt
  rw [e] at k fit last lt
  obtain ⟨ws, run, has⟩ := run_of_fit (P := program C α) G ⟨C, α⟩ _ rfl k (fit_of fit)
  refine ⟨ws, run, finals_of has last, fun c hc => ?_⟩
  have a := has ⟨c.first + c.call.main, (Nat.add_le_add_left (main_le _) _).trans_lt (lt c hc)⟩
  have b := has ⟨c.out, lt c hc⟩
  have k := (agree_get _ _ same).2 c hc
  exact ⟨a.1.trans k.1, a.2.1.trans k.2.1, b.1.trans k.2.2.1, b.2.2.1.trans k.2.2.2⟩
end Graupel.Trace
