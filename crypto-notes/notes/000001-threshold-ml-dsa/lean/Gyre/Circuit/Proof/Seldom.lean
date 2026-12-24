import Gyre.Circuit.Proof.RareSlots
import Gyre.Circuit.Proof.Generates
/-! # The spare values seldom run out -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
attribute [local irreducible] List.range places setAt slotX bitVal share prepare keyPrepare keyOn Circ.run Nat.choose

theorem choose_le (n k : ℕ) : (n.choose k : ℝ) ≤ n ^ k / k.factorial := Nat.choose_le_pow_div k n
theorem square_ne (x : Fq) (h : x ≠ 0) : x * x ≠ 0 := mul_ne_zero h h
theorem cube_ne (x : Fq) (h : x ≠ 0) : x * (x * x) ≠ 0 := mul_ne_zero h (mul_ne_zero h h)
theorem term_le {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) : (n.choose k : ℝ) * p ^ k ≤ n ^ k / k.factorial * p ^ k :=
  mul_le_mul_of_nonneg_right (choose_le n k) (pow_nonneg hp k)
theorem none_or {α : Type} (o : Option α) : o = none ∨ ∃ a, o = some a := by cases o <;> simp

theorem key_seldom : share (fun κ : KeyTape Fq => (keyPrepare κ).run.2 = none) ≤ 1 / 2 ^ 113 := by
  have h1 := zeros_rare (N := 11544) (off := 0) (n := 264) (m := 256) (by norm_num) (by norm_num) square_ne
  have h2 := zeros_rare (N := 11544) (off := 264) (n := 5640) (m := 5632) (by norm_num) (by norm_num) cube_ne
  refine ((share_mono fun κ h => ?_).trans ((share_or _ _).trans (add_le_add (h1.trans (term_le (by positivity)))
    (h2.trans (term_le (by positivity)))))).trans (by norm_num [Nat.factorial])
  rcases none_or (places 264 256 fun i => nth κ (0 + i) * nth κ (0 + i) ≠ 0) with e | ⟨p, e⟩
  · exact .inl e
  rcases none_or (places 5640 5632 fun i => nth κ (264 + i) * (nth κ (264 + i) * nth κ (264 + i)) ≠ 0) with e' | ⟨p', e'⟩
  · exact .inr e'
  have hf : KeyFits (kA κ) (kT κ) p p' := ⟨(places_congr fun i _ => by rw [kA, zero_add]).trans e, e'⟩
  rw [keyPrepare_on, keyOn_run hf] at h
  cases h
theorem attempt_seldom (A : Mat) : share (fun τ : Tape Fq => (prepare A τ).run.2 = none) ≤ 1 / 2 ^ 18 := by
  have h1 := zeros_rare (N := 137077) (off := 0) (n := 80453) (m := 80450) (by norm_num) (by norm_num) square_ne
  have h2 := zeros_rare (N := 137077) (off := 80453) (n := 5635) (m := 5632) (by norm_num) (by norm_num) cube_ne
  have h3 := slots_rare (N := 137077) (n := 80453) (m := 80450) (off := 91723) (by norm_num) (by norm_num) (by norm_num)
  refine ((share_mono fun τ h => ?_).trans ((share_or _ _).trans (add_le_add (h1.trans (term_le (by positivity)))
    ((share_or _ _).trans (add_le_add (h2.trans (term_le (by positivity))) (h3.trans (term_le (by positivity)))))))).trans
    (by norm_num [Nat.factorial])
  rcases none_or (places 80453 80450 fun i => nth τ (0 + i) * nth τ (0 + i) ≠ 0) with e | ⟨p, e⟩
  · exact .inl e
  have e1 : places 80453 80450 (fun i => nth τ i * nth τ i ≠ 0) = some p := (places_congr fun i _ => by rw [zero_add]).trans e
  rcases none_or (places 5635 5632 fun i => nth τ (80453 + i) * (nth τ (80453 + i) * nth τ (80453 + i)) ≠ 0) with e' | ⟨p', e'⟩
  · exact .inr (.inl e')
  rcases none_or (places 2830 2816 fun k => ¬ IsSquare (nth τ (91723 + k) ^ 2 * slotX (fun i => bitVal (nth τ (p i))) k))
    with e'' | ⟨slot, e''⟩
  · exact .inr (.inr ⟨p, e1, e''⟩)
  rw [prepare_run A (h := ⟨p, p', slot⟩) ⟨e1, e', e''⟩] at h
  cases h
theorem seldom : Seldom := ⟨measure_le key_seldom, fun A => measure_le (attempt_seldom A)⟩
end Gyre.Circuit
