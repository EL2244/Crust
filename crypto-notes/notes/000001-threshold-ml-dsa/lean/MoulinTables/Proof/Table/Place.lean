import MoulinTables.Proof.Table.Masses
import MoulinCores.Proof.Table.Tilt

/-! # One place of a table: moments and the total of the tilt -/
noncomputable section
namespace MoulinTables.Moment
open Common Common.Gauss Finset Real
open MoulinCores (mean_exp_symm le_cosh restAtZero)
open scoped ENNReal

/-- Half the squared shift, in units of the deviation. -/
def half (v Δ : ℝ) (n : ℤ) : ℝ := n ^ 2 / (2 * v * Δ ^ 2)
/-- The table is even, lies under its Gaussian off 0, and its tilt loses little mass. -/
structure Under (μ : PMF ℤ) (v : ℝ) : Prop where
  pos : 0 < v
  even : ∀ x, μ (-x) = μ x
  le : ∀ x ≠ 0, μ x ≤ gauss √v 0 x
  low : ∀ Δ n, 0 < Δ → half v Δ n ≤ 9 / 10 ^ 5 → 1 - half v Δ n / 10 ^ 13 ≤ totalAt μ v Δ n

theorem half_nonneg {v : ℝ} (hv : 0 < v) (Δ n) : 0 ≤ half v Δ n := by unfold half; positivity
theorem ratioAt_eq {v Δ : ℝ} (hv : 0 < v) (hΔ : 0 < Δ) (n x : ℤ) : ratioAt v Δ n x = -(n / (Δ * v)) * x - half v Δ n := by
  unfold ratioAt half; field_simp; ring

theorem mgf_under {μ : PMF ℤ} {v : ℝ} (hv : 0 < v) (even : ∀ x, μ (-x) = μ x) (le : ∀ x ≠ 0, μ x ≤ gauss √v 0 x) (l : ℝ) :
    mean μ (fun x => .ofReal (exp (l * x))) ≤ .ofReal (exp (l ^ 2 * v / 2)) := by
  have s := (sqrt_pos.2 hv).ne'
  have g := mgf_le s l
  rw [sq_sqrt hv.le, mean_exp_symm _ (fun x => by simpa using gauss_neg s 0 x)] at g
  rw [mean_exp_symm _ even]
  refine le_trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun x => ?_)) g
  by_cases hx : x = 0
  · simp [hx]
  · exact mul_le_mul' (le x hx) le_rfl
theorem Under.mgf {μ : PMF ℤ} {v Δ : ℝ} (h : Under μ v) (hΔ : 0 < Δ) (n : ℤ) (s : ℝ) :
    mean μ (fun x => .ofReal (exp (s * ratioAt v Δ n x))) ≤ .ofReal (exp (s * (s - 1) * half v Δ n)) := by
  have hv := h.pos
  have e (x : ℤ) : ENNReal.ofReal (exp (s * ratioAt v Δ n x)) = .ofReal (exp (-(s * half v Δ n))) * .ofReal (exp (-(s * n / (Δ * v)) * x)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ratioAt_eq hv hΔ]; congr 2; ring
  simp only [e, mean_mul]
  refine (mul_le_mul' le_rfl (mgf_under hv h.even h.le _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; unfold half; field_simp; ring
theorem Under.total_le {μ : PMF ℤ} {v Δ : ℝ} (h : Under μ v) (hΔ : 0 < Δ) (n : ℤ) : totalAt μ v Δ n ≤ 1 := by
  have := h.mgf hΔ n 1
  simp only [one_mul, sub_self, zero_mul, exp_zero] at this
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one this
theorem Under.mean_eq {μ : PMF ℤ} {v Δ : ℝ} (h : Under μ v) (hΔ : 0 < Δ) (n : ℤ) :
    mean μ (fun x => .ofReal (exp (ratioAt v Δ n x))) = .ofReal (totalAt μ v Δ n) := by
  have := h.mgf hΔ n 1
  simp only [one_mul] at this
  rw [totalAt, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)]

theorem poly_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 9 / 10 ^ 5) : (1 - w / 10 ^ 13) * exp w ≤
    1 + (1 - 98 / 10 ^ 15) * w + (1 - 2 / 10 ^ 12) * (w ^ 2 / 2) + (1 - 2 / 10 ^ 11) * (w ^ 3 / 6) + (1 - 2 / 10 ^ 10) * (w ^ 4 / 24) := by
  have e := Real.exp_bound' h0 (by linarith) (n := 5) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at e
  have g := add_one_le_exp w
  have p2 : w ^ 2 ≤ 9 / 10 ^ 5 * w := by nlinarith
  have p3 : w ^ 3 ≤ 9 / 10 ^ 5 * w ^ 2 := by nlinarith [sq_nonneg w]
  have p4 : w ^ 4 ≤ 9 / 10 ^ 5 * w ^ 3 := by nlinarith [pow_nonneg h0 3]
  have p5 : w ^ 5 ≤ 9 / 10 ^ 5 * w ^ 4 := by nlinarith [pow_nonneg h0 4]
  have p : w ≤ w * exp w := by nlinarith
  nlinarith

/-- The even moments of a list are nearly those of a normal value of the variance `a/b`. -/
def Moments (ms : List ℕ) (n k a b : ℕ) : Prop :=
  (10 ^ 15 - 98) * (a * 2 ^ k) ≤ 10 ^ 15 * b * ∑ m ∈ range n, ms.getD m 0 * m ^ 2 ∧
  (10 ^ 12 - 2) * (3 * a ^ 2 * 2 ^ k) ≤ 10 ^ 12 * b ^ 2 * ∑ m ∈ range n, ms.getD m 0 * m ^ 4 ∧
  (10 ^ 11 - 2) * (15 * a ^ 3 * 2 ^ k) ≤ 10 ^ 11 * b ^ 3 * ∑ m ∈ range n, ms.getD m 0 * m ^ 6 ∧
  (10 ^ 10 - 2) * (105 * a ^ 4 * 2 ^ k) ≤ 10 ^ 10 * b ^ 4 * ∑ m ∈ range n, ms.getD m 0 * m ^ 8
instance (ms n k a b) : Decidable (Moments ms n k a b) := by unfold Moments; infer_instance

theorem under_of {n k a b : ℕ} {w : Fin (n + 1) → ℕ} {ms : List ℕ} {v : ℝ} (hv : v = a / b) (a0 : 0 < a) (b0 : 0 < b)
    (hw : ∀ j, w j = ms.getD j 0) (hs : ∑ m ∈ range (n + 1), ms.getD m 0 = 2 ^ k) (hl : ms.length ≤ n + 1)
    (hf : ∀ j ≠ 0, w j ≤ ⌊2 ^ k * (2 * (gauss √v 0 (j.val : ℤ)).toReal)⌋₊) (hm : Moments ms (n + 1) k a b) : Under (Row.signed w) v := by
  have a1 : (0 : ℝ) < a := by exact_mod_cast a0
  have b1 : (0 : ℝ) < b := by exact_mod_cast b0
  have v0 : 0 < v := by rw [hv]; positivity
  have s := (sqrt_pos.2 v0).ne'
  refine ⟨v0, fun x => by rw [signed_apply hw hs hl, signed_apply hw hs hl]; simp [massOf], fun x hx => ?_, fun Δ z hΔ hh => ?_⟩
  · rw [signed_apply hw hs hl]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    by_cases h : x.natAbs < n + 1
    · have f := hf ⟨x.natAbs, h⟩ fun e => hx (by have := congrArg Fin.val e; simp only [Fin.val_zero] at this; omega)
      have g : gauss √v 0 (x.natAbs : ℤ) = gauss √v 0 x := by
        rcases Int.natAbs_eq x with e | e
        · rw [← e]
        · conv_rhs => rw [e]
          simpa using (gauss_neg s 0 (x.natAbs : ℤ)).symm
      have := (Nat.cast_le.2 f).trans (Nat.floor_le (R := ℝ) (by positivity))
      rw [hw, g] at this
      rw [massOf, if_neg hx, div_le_iff₀ (by positivity), pow_succ]; linarith
    · rw [massOf, List.getD_eq_default _ _ (by omega)]; simp
  · obtain ⟨n1, n2, n3, n4⟩ := hm
    have n1 : (10 ^ 15 - 98) * (a * 2 ^ k) ≤ 10 ^ 15 * b * ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 2 := by
      have : ((10 ^ 15 - 98 : ℕ) : ℝ) = 10 ^ 15 - 98 := by norm_num
      rw [← this]; exact_mod_cast n1
    have n2 : (10 ^ 12 - 2) * (3 * a ^ 2 * 2 ^ k) ≤ 10 ^ 12 * b ^ 2 * ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 4 := by
      have : ((10 ^ 12 - 2 : ℕ) : ℝ) = 10 ^ 12 - 2 := by norm_num
      rw [← this]; exact_mod_cast n2
    have n3 : (10 ^ 11 - 2) * (15 * a ^ 3 * 2 ^ k) ≤ 10 ^ 11 * b ^ 3 * ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 6 := by
      have : ((10 ^ 11 - 2 : ℕ) : ℝ) = 10 ^ 11 - 2 := by norm_num
      rw [← this]; exact_mod_cast n3
    have n4 : (10 ^ 10 - 2) * (105 * a ^ 4 * 2 ^ k) ≤ 10 ^ 10 * b ^ 4 * ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 8 := by
      have : ((10 ^ 10 - 2 : ℕ) : ℝ) = 10 ^ 10 - 2 := by norm_num
      rw [← this]; exact_mod_cast n4
    have n0 : ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) = 2 ^ k := by exact_mod_cast hs
    have K : (0 : ℝ) < 2 ^ k := by positivity
    have w0 := half_nonneg v0 Δ z
    have e : totalAt (Row.signed w) v Δ z * exp (half v Δ z) = ∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) / 2 ^ k * cosh (z / (Δ * v) * m) := by
      have c (m : ℕ) : (ms.getD m 0 : ℝ≥0∞) / 2 ^ (k + 1) * (.ofReal (exp (ratioAt v Δ z m)) + .ofReal (exp (ratioAt v Δ z (-m)))) =
          .ofReal ((ms.getD m 0 : ℝ) / 2 ^ (k + 1) * (exp (ratioAt v Δ z m) + exp (ratioAt v Δ z (-m)))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_pow (by norm_num)]
        simp
      rw [totalAt, mean_signed hw hs, sum_congr rfl fun m _ => c m, ← ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity,
        ENNReal.toReal_ofReal (sum_nonneg fun m _ => by positivity), sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_assoc, add_mul, ← exp_add, ← exp_add, cosh_eq, ratioAt_eq v0 hΔ, ratioAt_eq v0 hΔ, sub_add_cancel, sub_add_cancel, pow_succ]
      push_cast
      rw [neg_mul_neg, neg_mul]; field_simp; ring
    have sq : (z / (Δ * v)) ^ 2 = 2 * half v Δ z / v := by unfold half; field_simp
    generalize half v Δ z = u at *
    generalize z / (Δ * v) = t at *
    have l : (∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ)) / 2 ^ k + (∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 2) / (v * 2 ^ k) * u +
        (∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 4) / (3 * v ^ 2 * 2 ^ k) * (u ^ 2 / 2) +
        (∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 6) / (15 * v ^ 3 * 2 ^ k) * (u ^ 3 / 6) +
        (∑ m ∈ range (n + 1), (ms.getD m 0 : ℝ) * m ^ 8) / (105 * v ^ 4 * 2 ^ k) * (u ^ 4 / 24) ≤ totalAt (Row.signed w) v Δ z * exp u := by
      rw [e]
      simp only [sum_div, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun m _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_cosh _) (by positivity))
      rw [show (t * m) ^ 4 = (t ^ 2) ^ 2 * m ^ 4 by ring, show (t * m) ^ 6 = (t ^ 2) ^ 3 * m ^ 6 by ring,
        show (t * m) ^ 8 = (t ^ 2) ^ 4 * m ^ 8 by ring, mul_pow t, sq]
      field_simp; ring
    refine le_of_mul_le_mul_right ((poly_le w0 hh).trans (le_trans ?_ l)) (exp_pos u)
    rw [n0, div_self K.ne', hv]
    gcongr <;> rw [le_div_iff₀ (by positivity)] <;> rw [← sub_nonneg] <;> field_simp <;> linarith

theorem under_wide (r : Row) : Under (Row.signed r.wideMasses) r.v₁ := by
  have f (j : Fin 16) (h : j ≠ 0) : r.wideMasses j ≤ ⌊2 ^ (r.t₁ + 3) * (2 * (gauss √r.v₁ 0 (j.val : ℤ)).toReal)⌋₊ := by
    rw [Row.wideMasses, restAtZero, if_neg h]
  have A : Moments wideA 16 51 8 3 := by decide +kernel
  have B : Moments wideB 16 50 34 15 := by decide +kernel
  cases r
  iterate 3 exact under_of (by norm_num [Row.v₁, Row.v₂]) (by norm_num) (by norm_num) (wide_eq _) (wide_sum _).1 (wide_sum _).2 f A
  exact under_of (by norm_num [Row.v₁, Row.v₂]) (by norm_num) (by norm_num) (wide_eq _) (wide_sum _).1 (wide_sum _).2 f B
theorem under_narrow (r : Row) : Under (Row.signed r.narrowMasses) r.v₂ := by
  have f (j : Fin 32) (h : j ≠ 0) : r.narrowMasses j ≤ ⌊2 ^ 63 * (2 * (gauss √r.v₂ 0 (j.val : ℤ)).toReal)⌋₊ := by
    rw [Row.narrowMasses, restAtZero, if_neg h]
    cases r
    exacts [Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, le_rfl]
  have A : Moments narrowA 32 63 8 1 := by decide +kernel
  have B : Moments narrowB 32 63 34 5 := by decide +kernel
  cases r
  iterate 3 exact under_of (by norm_num [Row.v₂]) (by norm_num) (by norm_num) (narrow_eq _) (narrow_sum _).1 (narrow_sum _).2 f A
  exact under_of (by norm_num [Row.v₂]) (by norm_num) (by norm_num) (narrow_eq _) (narrow_sum _).1 (narrow_sum _).2 f B

end MoulinTables.Moment
