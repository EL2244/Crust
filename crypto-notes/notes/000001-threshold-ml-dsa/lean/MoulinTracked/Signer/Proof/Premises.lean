import MoulinTracked.Signer.Proof.Ties
import Moulin.Witness.Test
import MoulinMajority.Lines.Proof.Profiles.Any
/-! # The statement's premises are those of the games below -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical
open Moulin.Proof.Lines (InRange Passes)
open scoped ENNReal
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable [K : Kit] [W : Widths] {s : Pair} {B : ℝ} {D : ℝ≥0∞}

theorem passes_iff : Passes R s ↔ KeyTest s := by
  simp only [Passes, Moulin.Proof.Lines.Rows.gram'_eq]; rw [R, row_old]; cases K.size <;> rfl
theorem nu_eq (v : Fp) (c : Challenge) : (Moulin.Proof.Lines.Chain.test R s).ν (v, c.1) = (test s).ν (v, c) := by
  rw [Moulin.Proof.Lines.Chain.test, test]; dsimp only
  refine (if_pos c.2).trans ?_
  rw [scales.1.1, scales.1.2]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [Moulin.Rejection.real, shift, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
theorem p₀_eq (v : Fp) (c c' j) : (Moulin.Proof.Lines.Chain.test R s).p₀ (v, c') j = (test s).p₀ (v, c) j := (rate_eq v).symm
theorem p_eq (v : Fp) (c : Challenge) (j x) : (Moulin.Proof.Lines.Chain.test R s).p (v, c.1) j x = (test s).p (v, c) j x := by
  rw [Moulin.Proof.Lines.Chain.test, test]; dsimp only
  refine (if_pos c.2).trans ?_
  rw [tilt_eq]; rfl
theorem fair_new (h : Rejection.Fair K.source (Moulin.Proof.Lines.Chain.test R s) B) : Rejection.Fair K.source (test s) B where
  shift_le a := nu_eq a.1 a.2 ▸ h.shift_le _
  p₀_nonneg a j := p₀_eq a.1 a.2 a.2.1 j ▸ h.p₀_nonneg _ j
  p₀_pos a := by simpa only [p₀_eq a.1 a.2] using h.p₀_pos (a.1, a.2.1)
  p₀_le a := by simpa only [p₀_eq a.1 a.2] using h.p₀_le (a.1, a.2.1)
  room a := by simpa only [p₀_eq a.1 a.2] using h.room (a.1, a.2.1)
  p_nonneg a j x := p_eq a.1 a.2 j x ▸ h.p_nonneg _ j x
  p_le a x := by simpa only [p_eq] using h.p_le (a.1, a.2.1) x
  shut a j x := by simpa only [p_eq, p₀_eq a.1 a.2] using h.shut (a.1, a.2.1) j x
  window a j x := by simpa only [p_eq, p₀_eq a.1 a.2, nu_eq] using h.window (a.1, a.2.1) j x
  above_le a j x := by simpa only [p_eq, p₀_eq a.1 a.2, nu_eq] using h.above_le (a.1, a.2.1) j x
  above_ge a x := by simpa only [p_eq, p₀_eq a.1 a.2, nu_eq] using h.above_ge (a.1, a.2.1) x
theorem flat_new (h : Rejection.Flat (Moulin.Proof.Lines.Chain.test R s) D) : Rejection.Flat (test s) D := fun a => nu_eq a.1 a.2 ▸ h (a.1, a.2.1)
theorem off {a : Fp × Poly} (h : ¬ ((∃ o, a.2 = sampleInBall o) ∧ Moulin.Filter a.2)) :
    (Moulin.Proof.Lines.Chain.test R s).ν a = 0 ∧ ∀ j x, (Moulin.Proof.Lines.Chain.test R s).p a j x = (Moulin.Proof.Lines.Chain.test R s).p₀ a j :=
  have h' : ¬ ((∃ o, a.2 = sampleInBall o) ∧ Moulin.Proof.Lines.Filter a.2) := h
  ⟨by simp only [Moulin.Proof.Lines.Chain.test, if_neg h'], fun _ _ => by simp only [Moulin.Proof.Lines.Chain.test, if_neg h']⟩
theorem theta_zero (x : Pair) : Rejection.theta K.source 0 x = 0 := by simp [Rejection.theta, Moulin.Rejection.dot]
theorem fair_old (hB : 0 < B) (h : Rejection.Fair K.source (test s) B) : Rejection.Fair K.source (Moulin.Proof.Lines.Chain.test R s) B := by
  have c₀ := Moulin.Witness.challenge
  have on {p : Fp × Poly → Prop} (yes : ∀ v (c : Challenge), p (v, c.1))
      (no : ∀ a, ¬ ((∃ o, a.2 = sampleInBall o) ∧ Filter a.2) → p a) (a) : p a := by
    by_cases e : (∃ o, a.2 = sampleInBall o) ∧ Filter a.2
    exacts [yes a.1 ⟨a.2, e⟩, no a e]
  have n0 (a : Fp × Poly) (j) : 0 ≤ (Moulin.Proof.Lines.Chain.test R s).p₀ a j := (h.p₀_nonneg (a.1, c₀) j).trans_eq (p₀_eq a.1 c₀ a.2 j).symm
  have le (a : Fp × Poly) : ∑ j, (Moulin.Proof.Lines.Chain.test R s).p₀ a j ≤ 0.738 := by simpa only [← p₀_eq a.1 c₀ a.2] using h.p₀_le (a.1, c₀)
  refine ⟨on (fun v c => by simpa only [nu_eq] using h.shift_le (v, c)) fun a e => ?_, n0,
    fun a => by simpa only [← p₀_eq a.1 c₀ a.2] using h.p₀_pos (a.1, c₀), le,
    fun a => by simpa only [← p₀_eq a.1 c₀ a.2] using h.room (a.1, c₀),
    on (fun v c j x => (h.p_nonneg (v, c) j x).trans_eq (p_eq v c j x).symm) fun a e j x => (off e).2 j x ▸ n0 a j,
    on (fun v c x => by simpa only [p_eq] using h.p_le (v, c) x) fun a e x => by
      simp only [(off e).2]; exact (le a).trans (by norm_num),
    on (fun v c j x => by simpa only [p_eq, p₀_eq v c] using h.shut (v, c) j x) fun a e j x z => ((off e).2 j x).trans z,
    on (fun v c j x => by simpa only [p_eq, p₀_eq v c, nu_eq] using h.window (v, c) j x) fun a e j x _ _ => ?_,
    on (fun v c j x => by simpa only [p_eq, p₀_eq v c, nu_eq] using h.above_le (v, c) j x) fun a e j x z _ => ?_,
    on (fun v c x => by simpa only [p_eq, p₀_eq v c, nu_eq] using h.above_ge (v, c) x) fun a e x z _ => ?_⟩
  · rw [(off e).1, show Moulin.Rejection.dot 0 0 = 0 by simp [Moulin.Rejection.dot]]
    have := W.var_pos; positivity
  · rw [(off e).1, (off e).2, theta_zero, Real.exp_zero, mul_one, sub_self, abs_zero]
    have := n0 a j; positivity
  · rw [(off e).1, theta_zero] at z; linarith
  · rw [(off e).1, theta_zero] at z; linarith
theorem flat_old (h : Rejection.Flat (test s) D) : Rejection.Flat (Moulin.Proof.Lines.Chain.test R s) D := fun a => by
  by_cases e : (∃ o, a.2 = sampleInBall o) ∧ Filter a.2
  · rw [show (Moulin.Proof.Lines.Chain.test R s).ν a = _ from nu_eq a.1 ⟨a.2, e⟩]; exact h (a.1, ⟨a.2, e⟩)
  · rw [(off e).1]; simp
theorem tested_old (L : Moulin.Proof.Lines.Chain.Constants) (h : Tested L.B0 L.D) : Moulin.Proof.Lines.Chain.Tested L := fun _ s hs hp =>
  let ⟨B, b0, b1, f, g⟩ := h s hs (passes_iff.1 hp); ⟨B, b0, b1, fair_old b0 f, flat_old g⟩
theorem tested_new {B0 : ℝ} (h : ∀ s, InRange s → Passes R s → ∃ B, 0 < B ∧ B ≤ B0 ∧
    Rejection.Fair K.source (Moulin.Proof.Lines.Chain.test R s) B ∧ Rejection.Flat (Moulin.Proof.Lines.Chain.test R s) D) : Tested B0 D := fun s hs hp =>
  let ⟨B, b0, b1, f, g⟩ := h s hs (passes_iff.2 hp); ⟨B, b0, b1, fair_new f, flat_new g⟩
theorem fits_old (h : Roomy K.d₁ K.size.lift₁ W.f.1 ∧ Roomy K.d₂ K.size.lift₂ W.f.2) : Moulin.Proof.Lines.Chain.Fits := fun c => by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, b2, b3, b4, b5⟩ := h
  rw [show c.row = R from rfl, scales.2.1, scales.2.2]
  exact ⟨⟨Nat.cast_pos.2 a1, a5, a2, a3, a4⟩, Nat.cast_pos.2 b1, b5, b2, b3, b4⟩
end MoulinTracked.Signer
