import Common.Projection.Proof.Centred
import Common.Projection.Proof.Row

/-! # One row: E Theta(<pi, v> + y) <= rho, from the mean over a row, centred representatives, weighted AM-GM and the
three cases of one coordinate. -/

open scoped BigOperators Real

namespace Common.Projection

/-- One coordinate, all cases. -/
lemma coord_bound (hC : CaseC) {Q b u : ℝ} (hb : 0 < b) (h4 : 4 * b ≤ Q) (hu : u ≠ 0) (hQu : 2 * |u| ≤ Q) :
    Summable (fun n : ℤ => cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ sOf b u) ∧
    ∑' n : ℤ, cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ sOf b u ≤ rho := by
  have hu2 : 0 < u ^ 2 := lt_of_le_of_ne (sq_nonneg u) (Ne.symm (pow_ne_zero 2 hu))
  by_cases hbu : b ≤ |u|
  · have hs : sOf b u = 1 := by
      unfold sOf; apply max_eq_left; rw [div_le_one hu2]; exact sq_le_of_abs hb.le hbu
    simp only [hs, Real.rpow_one]
    exact caseA_holds Q b hb h4 u hbu hQu
  · push Not at hbu
    have hlt : u ^ 2 < b ^ 2 := by
      rw [← sq_abs u]; exact pow_lt_pow_left₀ hbu (abs_nonneg u) (by norm_num)
    have hs : sOf b u = b ^ 2 / u ^ 2 := by
      unfold sOf; apply max_eq_right; rw [le_div_iff₀ hu2, one_mul]; exact hlt.le
    have hs1 : 1 ≤ sOf b u := le_max_left _ _
    have hsu : sOf b u * u ^ 2 = b ^ 2 := by rw [hs]; field_simp
    rcases le_total (sOf b u) 2 with h2 | h2
    · exact caseB_holds Q b hb h4 u _ hs1 h2 hsu
    · exact hC Q b hb h4 u _ h2 hsu

lemma sum_w_eq_one {ι : Type} [Fintype ι] (u : ι → ℝ) (hN : 0 < ∑ i, u i ^ 2) :
    ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 2 / (∑ j, u j ^ 2) = 1 := by
  rw [← Finset.sum_div, div_eq_one_iff_eq hN.ne', Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · rfl
  · push Not at h; simp [h]

/-- Hop 4 from CaseC. -/
theorem rowBound_of (hC : CaseC) : RowBound := by
  intro m Q b hb h4 v y hv
  have hQr : (0 : ℝ) < Q := by linarith
  have hQ : 0 < Q := by exact_mod_cast hQr
  rw [rowMean_holds m (sc b) Q (sc_pos hb) hQr v y]
  set u : Fin m → ℝ := fun i => ((cm Q (v i) : ℤ) : ℝ) with hudef
  have hN : ∑ i, u i ^ 2 = nsq Q v := rfl
  have hNpos : 0 < ∑ i, u i ^ 2 := by rw [hN]; nlinarith [sq_pos_of_pos hb]
  set S := Finset.univ.filter (fun i => u i ≠ 0) with hS
  set w : Fin m → ℝ := fun i => u i ^ 2 / (∑ j, u j ^ 2) with hw
  set F : Fin m → ℤ → ℝ := fun i n => cf (sc b) Q n * (Real.cos (π * n * u i / Q) ^ 2) ^ sOf b (u i) with hF
  have hcb : ∀ i ∈ S, Summable (F i) ∧ ∑' n, F i n ≤ rho := by
    intro i hi
    have hu : u i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact coord_bound hC hb h4 hu (cm_abs Q hQ (v i))
  set R : ℤ → ℝ := fun n => ∑ i ∈ S, w i * F i n with hR
  have hRs : Summable R := summable_sum (fun i hi => (hcb i hi).1.mul_left (w i))
  have hterm : ∀ n : ℤ, cf (sc b) Q n * Real.cos (2 * π * n * y / Q) * ∏ i, Real.cos (π * n * v i / Q) ^ 2 ≤
      R n := by
    intro n
    have hc := cf_nonneg (sc b) Q hQr n
    have e : ∏ i, Real.cos (π * n * v i / Q) ^ 2 = ∏ i, Real.cos (π * n * u i / Q) ^ 2 :=
      Finset.prod_congr rfl (fun i _ => cos_sq_cm Q hQ n (v i))
    have hp : 0 ≤ ∏ i, Real.cos (π * n * u i / Q) ^ 2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
    have h1 : cf (sc b) Q n * Real.cos (2 * π * n * y / Q) * ∏ i, Real.cos (π * n * v i / Q) ^ 2 ≤
        cf (sc b) Q n * ∏ i, Real.cos (π * n * u i / Q) ^ 2 := by
      rw [e, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc
      have := Real.cos_le_one (2 * π * n * y / Q)
      nlinarith
    have h2 := amgm_cos u (fun i => π * n * u i / Q) b (fun i h => by simp [h]) hNpos (by rw [hN]; exact hv)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hc).trans (le_of_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hF, hw]; ring
  have hLs : Summable (fun n : ℤ => cf (sc b) Q n * Real.cos (2 * π * n * y / Q) *
      ∏ i, Real.cos (π * n * v i / Q) ^ 2) := by
    have := summable_cf_mul (sc_pos hb) hQr (fun n : ℤ => Real.cos (2 * π * n * y / Q) *
      ∏ i, Real.cos (π * n * v i / Q) ^ 2) (fun n => by
        rw [abs_mul]
        have h1 := Real.abs_cos_le_one (2 * π * n * y / Q)
        have h2 : |∏ i, Real.cos (π * n * v i / Q) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => sq_nonneg _))]
          exact Finset.prod_le_one₀ (fun i _ => sq_nonneg _) (fun i _ => Real.cos_sq_le_one _)
        nlinarith [abs_nonneg (Real.cos (2 * π * n * y / Q))])
    refine this.congr (fun n => by ring)
  refine (Summable.tsum_le_tsum hterm hLs hRs).trans ?_
  rw [show (∑' n, R n) = ∑ i ∈ S, w i * ∑' n, F i n from by
    rw [Summable.tsum_finsetSum (fun i hi => (hcb i hi).1.mul_left (w i))]
    exact Finset.sum_congr rfl (fun i _ => tsum_mul_left)]
  calc ∑ i ∈ S, w i * ∑' n, F i n ≤ ∑ i ∈ S, w i * rho := by
        refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hcb i hi).2 ?_)
        exact div_nonneg (sq_nonneg _) hNpos.le
    _ = rho := by rw [← Finset.sum_mul, sum_w_eq_one u hNpos, one_mul]

end Common.Projection
