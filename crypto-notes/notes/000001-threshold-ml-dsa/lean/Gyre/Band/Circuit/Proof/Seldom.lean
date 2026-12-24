import Gyre.Band.Circuit.Proof.Run
import Gyre.Circuit.Proof.Seldom
/-! # The spare values seldom run out -/
noncomputable section
namespace Gyre.Band.Circuit
open Common Classical Finset Gyre.Circuit
attribute [local irreducible] List.range places setAt slotX bitVal share prepare Circ.run Nat.choose

theorem attempt_seldom (A : Mat) : share (fun τ : Tape Fq => (prepare A τ).run.2 = none) ≤ 1 / 2 ^ 18 := by
  have h1 := zeros_rare (N := 155759) (off := 0) (n := 110405) (m := 110402) (by norm_num) (by norm_num) square_ne
  have h3 := slots_rare (N := 155759) (n := 110405) (m := 110402) (off := 110405) (by norm_num) (by norm_num) (by norm_num)
  refine ((share_mono fun τ h => ?_).trans ((share_or _ _).trans (add_le_add (h1.trans (term_le (by positivity)))
    (h3.trans (term_le (by positivity)))))).trans (by norm_num [Nat.factorial])
  rcases none_or (places 110405 110402 fun i => nth τ (0 + i) * nth τ (0 + i) ≠ 0) with e | ⟨p, e⟩
  · exact .inl e
  have e1 : places 110405 110402 (fun i => nth τ i * nth τ i ≠ 0) = some p := (places_congr fun i _ => by rw [zero_add]).trans e
  rcases none_or (places 2830 2816 fun k => ¬ IsSquare (nth τ (110405 + k) ^ 2 * slotX (fun i => bitVal (nth τ (p i))) k))
    with e' | ⟨slot, e'⟩
  · exact .inr ⟨p, e1, e'⟩
  rw [prepare_run A (h := ⟨p, slot⟩) ⟨e1, e'⟩] at h
  cases h
theorem seldom : Seldom := fun A => measure_le (attempt_seldom A)
end Gyre.Band.Circuit
