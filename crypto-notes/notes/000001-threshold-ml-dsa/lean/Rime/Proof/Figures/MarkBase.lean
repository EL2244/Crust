import Rime.Proof.Figures.Rows
open Common
noncomputable section
namespace Rime.Constants
open Real Shared.Games
open scoped ENNReal
variable {α β : Type}

theorem mark_avg_mono (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)
theorem mark_avg_const (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  rw [avg, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem mark_avg_add (p : PMF α) (f g : α → ℝ≥0∞) : avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem mark_avg_mul (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : avg p (fun x => c * f x) = c * avg p f := by
  simp only [avg, mul_left_comm _ c, ENNReal.tsum_mul_left]
theorem mark_bind_avg (p : PMF α) (k : α → PMF β) (y : β) : p.bind k y = avg p (k · y) := PMF.bind_apply ..
theorem mark_le_ofReal_of {p : PMF β} {y : β} {r : ℝ} (h : (p y).toReal ≤ r) : p y ≤ .ofReal r := by
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top y)]; exact ENNReal.ofReal_le_ofReal h
theorem mark_ofReal_le_of {p : PMF β} {y : β} {r : ℝ} (h : r ≤ (p y).toReal) : .ofReal r ≤ p y :=
  ENNReal.ofReal_le_of_le_toReal h
theorem mark_ofReal_max (r : ℝ) : ENNReal.ofReal (max r 0) = .ofReal r := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

def Gap (ℓ : Line) (P : Place) : Prop :=
  2 * ((ofPlace ℓ P).xe * P.nom) / P.Z + 1 / 2 ^ 59 ≤ (1 - 1183 ^ 2 / (P.V : ℚ)) * (2 * P.Qb / P.Z) ∧
  1 / 2 ^ 10 ≤ 2 * (P.Qb : ℚ) / P.Z ∧ ((P.Phi : ℚ) / 2 ^ 64) ^ 2 * (2 * P.Qb / P.Z) ≤ (45 / 1000) ^ 2
instance (ℓ : Line) (P : Place) : Decidable (Gap ℓ P) := by unfold Gap; infer_instance
theorem mark_slack : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, Gap ℓ P := by decide +kernel

structure Scale (P : Place) (Q : ℤ) (s D : ℝ) : Prop where
  (lt : Q < P.Qb) (s0 : 0 ≤ s) (D0 : 0 ≤ D) (sq : D ^ 2 = 2 * ((P.Qb - Q : ℤ) : ℝ) / P.Z) (DB : D ≤ bf P)
  (up : 2 ^ 28 * s ≤ D) (low : D - 1 / (2 ^ 32 * P.Z) ≤ 2 ^ 28 * s)

theorem bf_sq {P : Place} : bf P ^ 2 = 2 * P.Qb / P.Z := sq_sqrt (by positivity)

theorem scale_of {P : Place} (hZ : (0 : ℝ) < P.Z) {Q : ℤ} (h0 : 0 ≤ Q) (h : Q < P.Qb) :
    Scale P Q ((2 ^ 65 * (P.Qb - Q) * P.Z : ℤ).toNat.sqrt / (2 ^ 60 * P.Z)) √(2 * ((P.Qb - Q : ℤ) : ℝ) / P.Z) := by
  set n := (2 ^ 65 * (P.Qb - Q) * P.Z : ℤ).toNat with hn
  have d0 : (0 : ℝ) ≤ ((P.Qb - Q : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ P.Qb - Q by omega)
  have nv : (n : ℝ) = 2 ^ 65 * ((P.Qb - Q : ℤ) : ℝ) * P.Z := by
    have : (n : ℤ) = 2 ^ 65 * (P.Qb - Q) * P.Z :=
      Int.toNat_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by omega)) (by positivity))
    exact_mod_cast this
  have e : √(2 * ((P.Qb - Q : ℤ) : ℝ) / P.Z) = √n / (2 ^ 32 * P.Z) := by
    rw [← sqrt_sq (show (0 : ℝ) ≤ 2 ^ 32 * P.Z by positivity), ← sqrt_div (by positivity), nv]
    congr 1; field_simp
  have r1 : (n.sqrt : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
  have r2 : √n ≤ n.sqrt + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have t : 2 ^ 28 * ((n.sqrt : ℝ) / (2 ^ 60 * P.Z)) = n.sqrt / (2 ^ 32 * P.Z) := by field_simp
  refine ⟨h, by positivity, sqrt_nonneg _, sq_sqrt (by positivity), sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hZ.le), ?_, ?_⟩
  · have : (0 : ℝ) ≤ Q := by exact_mod_cast h0
    push_cast; linarith
  · rw [t, e]; exact div_le_div_of_nonneg_right r1 (by positivity)
  · rw [t, e, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem energy_lt {ℓ : Line} (hℓ : ℓ ∈ lines) {P : Place} (hP : P ∈ ℓ.places) {Q : ℤ}
    (h : (Q : ℝ) ≤ (ofPlace ℓ P).XE * P.nom) :
    2 * (Q : ℝ) / P.Z + 1 / 2 ^ 59 ≤ (1 - (ofPlace ℓ P).ω ^ 2) * bf P ^ 2 ∧ Q < P.Qb := by
  have f := (places_fine ℓ hℓ P hP).1
  have hZ : (0 : ℝ) < P.Z := f.Z_pos
  have s := (Rat.cast_le (K := ℝ)).2 (mark_slack ℓ hℓ P hP).1
  push_cast at s
  rw [← Shape.xe_cast] at s
  have w : (ofPlace ℓ P).ω ^ 2 = 1183 ^ 2 / (P.V : ℝ) := by
    change (1183 / √(P.V : ℝ)) ^ 2 = _
    rw [div_pow, sq_sqrt (by positivity)]
  have a : 2 * (Q : ℝ) / P.Z ≤ 2 * ((ofPlace ℓ P).XE * P.nom) / P.Z := div_le_div_of_nonneg_right (by linarith) hZ.le
  have k : 2 * (Q : ℝ) / P.Z + 1 / 2 ^ 59 ≤ (1 - (ofPlace ℓ P).ω ^ 2) * bf P ^ 2 := by
    rw [w, bf_sq]; norm_num at s ⊢; linarith
  refine ⟨k, ?_⟩
  have : 2 * (Q : ℝ) / P.Z < 2 * P.Qb / P.Z := by
    rw [← bf_sq]; nlinarith [sq_nonneg (ofPlace ℓ P).ω, sq_nonneg (bf P), mul_nonneg (sq_nonneg (ofPlace ℓ P).ω) (sq_nonneg (bf P))]
  rw [div_lt_div_iff_of_pos_right hZ] at this
  exact_mod_cast (show (Q : ℝ) < P.Qb by linarith)

theorem mark_verdictLaw_eq (P : Place) (c : Challenge) (N x : Pair) (v : Verdict) : verdictLaw P c N x v = avg xiLaw fun xi =>
    (do pure (floorOn P (2 * cross c N x + energy c N + P.lnMZ) (energy c N) xi (le (← unif (B 8))) (le (← unif (B 8)))) :
      PMF Verdict) v := mark_bind_avg ..
theorem mark_root_up : √((2 : ℝ) ^ 56 + 4) = 2 ^ 28 * √(1 + 2 ^ (-54 : ℤ)) := by
  rw [← sqrt_sq (show (0 : ℝ) ≤ 2 ^ 28 by positivity), ← sqrt_mul (by positivity)]; congr 1; norm_num
end Rime.Constants
