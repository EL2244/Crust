import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # A curve in eight pieces along which a tail falls as 2^-l -/
noncomputable section
namespace Refine.Glaze.Tb
open Real Set

/-- Piece i has l from 2^i to 2^(i + 1), for w from -2 to 2. -/
def rate (i : ℕ) : ℝ := 2 ^ i * log 2 / 4
/-- 2^-l. -/
def fall (i : ℕ) (w : ℝ) : ℝ := exp (-(rate i * (w + 6)))
theorem rate_pos (i : ℕ) : 0 < rate i := by have := log_pos one_lt_two; unfold rate; positivity
theorem fall_pos (i : ℕ) (w : ℝ) : 0 < fall i w := exp_pos _
theorem fall_join (i : ℕ) : fall i 2 = fall (i + 1) (-2) := by unfold fall rate; congr 1; ring
theorem fall_der (i : ℕ) (w : ℝ) : HasDerivAt (fall i) (-(rate i * fall i w)) w := by
  have := (((hasDerivAt_id' w).add_const 6).const_mul (rate i)).fun_neg.exp
  exact this.congr_deriv (by simp only [fall]; ring)
theorem fall_first : fall 0 (-2) = 1 / 2 := by
  rw [fall, rate, show -(2 ^ 0 * log 2 / 4 * (-2 + 6)) = -log 2 by ring, exp_neg, exp_log two_pos]; norm_num
theorem fall_last : fall 7 2 = 1 / 2 ^ 256 := by
  rw [fall, rate, show -(2 ^ 7 * log 2 / 4 * (2 + 6)) = -((256 : ℕ) * log 2) by push_cast; ring, exp_neg, exp_nat_mul, exp_log two_pos,
    one_div]
theorem ends : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 ∧ (2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by constructor <;> norm_num

/-- A function that changes slowly on each piece and between pieces is nearly constant. -/
theorem steady {H H' : ℕ → ℝ → ℝ} (pos : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, 0 < H i w)
    (der : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, HasDerivAt (H i) (H' i w) w ∧ |H' i w| ≤ 1 / 2 ^ 100 * H i w)
    (jump : ∀ i < 7, |H (i + 1) (-2) - H i 2| ≤ 1 / 2 ^ 100 * H i 2) :
    ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, |H i w - H 0 (-2)| ≤ 1 / 2 ^ 93 * H 0 (-2) := by
  have on (i) (hi : i < 8) (w) (hw : w ∈ Icc (-2 : ℝ) 2) : |log (H i w) - log (H i (-2))| ≤ 4 / 2 ^ 100 := by
    have := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => log (H i x))
      (f' := fun x => H' i x / H i x) (C := 1 / 2 ^ 100) (fun x hx => ((der i hi x hx).1.log (pos i hi x hx).ne').hasDerivWithinAt)
      (fun x hx => by rw [norm_eq_abs, abs_div, abs_of_pos (pos i hi x hx), div_le_iff₀ (pos i hi x hx)]; exact (der i hi x hx).2)
      ends.1 hw
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (show 0 ≤ w - -2 by linarith [hw.1])] at this
    linarith [hw.2]
  have over (i) (hi : i < 7) : |log (H (i + 1) (-2)) - log (H i 2)| ≤ 2 / 2 ^ 100 := by
    have a := pos (i + 1) (by omega) _ ends.1
    have b := pos i (by omega) _ ends.2
    have j := abs_le.1 (jump i hi)
    have u := log_le_sub_one_of_pos (div_pos a b)
    have v := log_le_sub_one_of_pos (div_pos b a)
    rw [log_div a.ne' b.ne'] at u
    rw [log_div b.ne' a.ne'] at v
    have u' : H (i + 1) (-2) / H i 2 ≤ 1 + 2 / 2 ^ 100 := by rw [div_le_iff₀ b]; linarith
    have v' : H i 2 / H (i + 1) (-2) ≤ 1 + 2 / 2 ^ 100 := by rw [div_le_iff₀ a]; linarith
    rw [abs_le]; constructor <;> linarith
  have all (i) (hi : i < 8) : |log (H i (-2)) - log (H 0 (-2))| ≤ i * (6 / 2 ^ 100) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := abs_le.1 (ih (by omega)); have := abs_le.1 (on i (by omega) 2 ends.2); have := abs_le.1 (over i (by omega))
      rw [abs_le]; push_cast; constructor <;> linarith
  intro i hi w hw
  have k := pos 0 (by omega) _ ends.1
  have : (i : ℝ) ≤ 7 := by exact_mod_cast (by omega : i ≤ 7)
  have d : |log (H i w) - log (H 0 (-2))| ≤ 1 / 2 ^ 94 := by
    have := abs_le.1 (all i hi); have := abs_le.1 (on i hi w hw)
    rw [abs_le]; constructor <;> linarith
  have e := abs_exp_sub_one_le (d.trans (by norm_num))
  rw [exp_sub, exp_log (pos i hi w hw), exp_log k, div_sub_one k.ne', abs_div, abs_of_pos k, div_le_iff₀ k] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by linarith) k.le)

/-- If q falls at the rate H times that of 2^-l, it stays near κ 2^-l, up to its value at the far end. -/
theorem barrier {q H : ℕ → ℝ → ℝ} {κ η s : ℝ} (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (der : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, HasDerivAt (q i) (-(H i w * (rate i * fall i w))) w)
    (near : ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, |H i w - κ| ≤ η * κ) (join : ∀ i < 7, q i 2 = q (i + 1) (-2))
    (last : 0 ≤ q 7 2 ∧ q 7 2 ≤ s) :
    ∀ i < 8, ∀ w ∈ Icc (-2 : ℝ) 2, |q i w - κ * fall i w| ≤ η * κ * fall i w + (s + κ / 2 ^ 256) := by
  have on (i) (hi : i < 8) (w) (hw : w ∈ Icc (-2 : ℝ) 2) : q i w - κ * (1 + η) * fall i w ≤ q i 2 - κ * (1 + η) * fall i 2 ∧
      q i 2 - κ * (1 - η) * fall i 2 ≤ q i w - κ * (1 - η) * fall i w := by
    have d (c : ℝ) (x) (hx : x ∈ Icc (-2 : ℝ) 2) : HasDerivAt (fun x => q i x - c * fall i x) ((c - H i x) * (rate i * fall i x)) x := by
      exact ((der i hi x hx).fun_sub ((fall_der i x).const_mul c)).congr_deriv (by ring)
    have p (x) : 0 ≤ rate i * fall i x := (mul_pos (rate_pos i) (fall_pos i x)).le
    exact ⟨monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => (d _ x hx).continuousAt.continuousWithinAt)
        (fun x hx => (d _ x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx => mul_nonneg (by linarith [(abs_le.1 (near i hi x (interior_subset hx))).2]) (p x)) hw ends.2 hw.2,
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun x hx => (d _ x hx).continuousAt.continuousWithinAt)
        (fun x hx => (d _ x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx => mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 (near i hi x (interior_subset hx))).1]) (p x)) hw ends.2 hw.2⟩
  have down (j i) (e : i + j = 7) : q i 2 - κ * (1 + η) * fall i 2 ≤ q 7 2 - κ * (1 + η) * fall 7 2 ∧
      q 7 2 - κ * (1 - η) * fall 7 2 ≤ q i 2 - κ * (1 - η) * fall i 2 := by
    induction j generalizing i with
    | zero => obtain rfl : i = 7 := e; exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have a := ih (i + 1) (by omega)
      have b := on (i + 1) (by omega) _ ends.1
      rw [join i (by omega), fall_join]
      exact ⟨b.1.trans a.1, a.2.trans b.2⟩
  intro i hi w hw
  have a := on i hi w hw
  have b := down (7 - i) i (by omega)
  rw [fall_last] at b
  have := mul_nonneg hκ hη
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, last.1, last.2]

/-- A level that lies between the values of a monotone function at y - ε and y + ε has its quantile within ε of y. -/
theorem quantile_near {Φ : ℝ → ℝ} (m : Monotone Φ) {c y ε : ℝ} (lo : Φ (y - ε) < c) (hi : c ≤ Φ (y + ε)) :
    |y - sInf {z | c ≤ Φ z}| ≤ ε := by
  have low : ∀ z ∈ {z | c ≤ Φ z}, y - ε ≤ z := fun z hz => by
    by_contra h
    exact absurd (hz.trans (m (not_le.1 h).le)) (not_le.2 lo)
  have a := csInf_le ⟨_, low⟩ hi
  have b := le_csInf (s := {z | c ≤ Φ z}) ⟨y + ε, hi⟩ low
  rw [abs_le]; constructor <;> linarith

end Refine.Glaze.Tb
