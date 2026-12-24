import Mathlib
/-! Counting core: Rankin bound and list size; ellipsoid, AM-GM and packing. -/
open Finset Module MeasureTheory
namespace OpeningCounts

section list_count
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- points of the B-ball pairwise farther than √2 B: at most dim+1. -/
theorem rankin {ι : Type*} (S : Finset ι) (x : ι → E) (B : ℝ) (hx : ∀ i ∈ S, ‖x i‖ ≤ B)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Real.sqrt 2 * B < ‖x i - x j‖) :
    S.card ≤ finrank ℝ E + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx v hv)
  have neg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (x i) (x j) < 0 := by
    intro i hi j hj hij
    have h := far i hi j hj hij
    have h2 : (Real.sqrt 2 * B) ^ 2 < ‖x i - x j‖ ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sub_sq_real] at h2
    have a := pow_le_pow_left₀ (norm_nonneg _) (hx i hi) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (hx j hj) 2
    linarith
  have li : LinearIndependent ℝ (fun i : S.erase v => x i) := by
    refine LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ E) ?_
      (-(innerₗ E (x v))) _ ?_ ?_
    · intro y hy
      simpa using real_inner_self_pos.mpr hy
    · intro i
      have := neg v hv i (mem_of_mem_erase i.2) (ne_of_mem_erase i.2).symm
      simpa using this
    · intro i j hij
      exact (neg i (mem_of_mem_erase i.2) j (mem_of_mem_erase j.2)
        (fun h => hij (Subtype.ext h))).le
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe, card_erase_of_mem hv] at this
  omega

example : (({1, -1} : Finset ℝ).card = finrank ℝ ℝ + 1) ∧ Real.sqrt 2 * 1 < ‖(1:ℝ) - (-1)‖ := by
  refine ⟨by rw [card_pair (by norm_num)]; simp, ?_⟩
  norm_num
end list_count

section row_geometry
variable {Pl : Type*} [Fintype Pl]
/-- at one place -/
theorem place (c c' f f' : ℂ) :
    ‖c' * f - c * f'‖ ^ 2 ≤ (‖c‖ ^ 2 + ‖c'‖ ^ 2) * (‖f‖ ^ 2 + ‖f'‖ ^ 2) := by
  have h := norm_sub_le (c' * f) (c * f')
  rw [norm_mul, norm_mul] at h
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖c'‖ * ‖f'‖ - ‖c‖ * ‖f‖)]

/-- n places, |x|^2 = (1/n) Σ|x_v|^2. With A_v^2 = 8β²(|c_v|²+|c'_v|²) (fixed by c,c'),
mean A_v² ≤ (4τβ)², and x+y (|y| ≤ r) lies in the ellipsoid (1+t)A_v²+(1+1/t)r². -/
theorem ellipsoid (c c' : Pl → ℂ) (τ β r t : ℝ) (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t)
    (h1 : ∑ v, ‖c v‖ ^ 2 ≤ Fintype.card Pl * τ ^ 2) (h2 : ∑ v, ‖c' v‖ ^ 2 ≤ Fintype.card Pl * τ ^ 2) :
    ∑ v, 8 * β ^ 2 * (‖c v‖ ^ 2 + ‖c' v‖ ^ 2) ≤ Fintype.card Pl * (4 * τ * β) ^ 2 ∧
    ∀ f f' y : Pl → ℂ, ∑ v, ‖f v‖ ^ 2 ≤ Fintype.card Pl * (2 * β) ^ 2 →
      ∑ v, ‖f' v‖ ^ 2 ≤ Fintype.card Pl * (2 * β) ^ 2 → ∑ v, ‖y v‖ ^ 2 ≤ Fintype.card Pl * r ^ 2 →
      ∑ v, ‖c' v * f v - c v * f' v + y v‖ ^ 2 /
        ((1 + t) * (8 * β ^ 2 * (‖c v‖ ^ 2 + ‖c' v‖ ^ 2)) + (1 + 1 / t) * r ^ 2)
        ≤ (Fintype.card Pl : ℝ) := by
  constructor
  · rw [← mul_sum, sum_add_distrib]
    nlinarith [sq_nonneg β]
  intro f f' y k1 k2 k3
  have step : ∀ v, ‖c' v * f v - c v * f' v + y v‖ ^ 2 /
        ((1 + t) * (8 * β ^ 2 * (‖c v‖ ^ 2 + ‖c' v‖ ^ 2)) + (1 + 1 / t) * r ^ 2)
      ≤ (‖f v‖ ^ 2 + ‖f' v‖ ^ 2) / ((1 + t) * (8 * β ^ 2)) + ‖y v‖ ^ 2 / ((1 + 1 / t) * r ^ 2) := by
    intro v
    have p := place (c v) (c' v) (f v) (f' v)
    have tri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c' v * f v - c v * f' v) (y v)) 2
    generalize ‖c' v * f v - c v * f' v + y v‖ ^ 2 = s at *
    have x0 := norm_nonneg (c' v * f v - c v * f' v)
    generalize ‖c' v * f v - c v * f' v‖ = x at *
    have C0 : 0 ≤ ‖c v‖ ^ 2 + ‖c' v‖ ^ 2 := by positivity
    have F0 : 0 ≤ ‖f v‖ ^ 2 + ‖f' v‖ ^ 2 := by positivity
    generalize ‖c v‖ ^ 2 + ‖c' v‖ ^ 2 = C at *
    generalize ‖f v‖ ^ 2 + ‖f' v‖ ^ 2 = F at *
    have w0 := norm_nonneg (y v)
    generalize ‖y v‖ = w at *
    have a0 : 0 < (1 + t) * (8 * β ^ 2) := by positivity
    have b0 : 0 < (1 + 1 / t) * r ^ 2 := by positivity
    rw [← mul_assoc (1 + t)]
    generalize (1 + t) * (8 * β ^ 2) = a at *
    generalize (1 + 1 / t) * r ^ 2 = b at *
    rw [div_le_iff₀ (by positivity)]
    have e : (F / a + w ^ 2 / b) * (a * C + b) = C * F + w ^ 2 + (F * (b / a) + w ^ 2 * C * (a / b)) := by
      field_simp; ring
    have cr : 2 * x * w ≤ F * (b / a) + w ^ 2 * C * (a / b) := by
      have m : F * (b / a) * (w ^ 2 * C * (a / b)) = C * F * w ^ 2 := by field_simp
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      nlinarith [sq_nonneg (F * (b / a) - w ^ 2 * C * (a / b)), mul_le_mul_of_nonneg_right p (sq_nonneg w)]
    rw [e]; nlinarith
  refine (sum_le_sum fun v _ => step v).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib]
  have e1 : (∑ v, ‖f v‖ ^ 2 + ∑ v, ‖f' v‖ ^ 2) / ((1 + t) * (8 * β ^ 2)) ≤ Fintype.card Pl / (1 + t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e2 : (∑ v, ‖y v‖ ^ 2) / ((1 + 1 / t) * r ^ 2) ≤ Fintype.card Pl / (1 + 1 / t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 1 + 1 / t := by positivity
    nlinarith
  have : (Fintype.card Pl : ℝ) / (1 + t) + Fintype.card Pl / (1 + 1 / t) = Fintype.card Pl := by
    field_simp; ring
  linarith

theorem amgm {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (M : ℝ)
    (h : ∑ i, z i ≤ Fintype.card ι * M) : ∏ i, z i ≤ M ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  have n0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have g := Real.geom_mean_le_arith_mean univ (fun _ => 1) z (by simp) (by simpa using Fintype.card_pos)
    (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at g
  have p0 : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  have g2 := g.trans ((div_le_iff₀' n0).mpr h)
  have := pow_le_pow_left₀ (Real.rpow_nonneg p0 _) g2 (Fintype.card ι)
  rwa [Real.rpow_inv_natCast_pow p0 Fintype.card_ne_zero] at this

theorem titu (x w C F a b : ℝ) (C0 : 0 ≤ C) (F0 : 0 ≤ F) (a0 : 0 < a) (b0 : 0 < b)
    (p : x ^ 2 ≤ C * F) : (x + w) ^ 2 / (a * C + b) ≤ F / a + w ^ 2 / b := by
  rw [div_le_iff₀ (by positivity)]
  have e : (F / a + w ^ 2 / b) * (a * C + b) = C * F + w ^ 2 + (F * (b / a) + w ^ 2 * C * (a / b)) := by
    field_simp; ring
  have cr : 2 * x * w ≤ F * (b / a) + w ^ 2 * C * (a / b) := by
    have m : F * (b / a) * (w ^ 2 * C * (a / b)) = C * F * w ^ 2 := by field_simp
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    nlinarith [sq_nonneg (F * (b / a) - w ^ 2 * C * (a / b)), mul_le_mul_of_nonneg_right p (sq_nonneg w)]
  rw [e]; nlinarith

/-- AM-GM and the best t = r/A: product of squared axes ≤ (A+r)^(2n). -/
theorem best_t (A2 : Pl → ℝ) (h0 : ∀ v, 0 ≤ A2 v) (A r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (h : ∑ v, A2 v ≤ Fintype.card Pl * A ^ 2) :
    ∏ v, ((1 + r / A) * A2 v + (1 + 1 / (r / A)) * r ^ 2) ≤ ((A + r) ^ 2) ^ Fintype.card Pl := by
  refine amgm _ (fun v => by have := h0 v; positivity) _ ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + r / A by positivity)
  have e : (Fintype.card Pl : ℝ) * (A + r) ^ 2 = (1 + r / A) * (Fintype.card Pl * A ^ 2)
      + Fintype.card Pl * ((1 + 1 / (r / A)) * r ^ 2) := by field_simp; ring
  linarith

/-- covering radius of the span of b_i: ≤ (1/2) sqrt(Σ|b_i|²). -/
theorem covering {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (b : ι → E) (t : ι → ℝ) :
    ∃ n : ι → ℤ, ‖∑ i ∈ S, (t i - n i) • b i‖ ^ 2 ≤ (∑ i ∈ S, ‖b i‖ ^ 2) / 4 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j S hj ih =>
    obtain ⟨n, hn⟩ := ih
    have key : ∀ k : ℤ, ∑ i ∈ insert j S, (t i - Function.update n j k i) • b i
        = (t j - k) • b j + ∑ i ∈ S, (t i - n i) • b i := by
      intro k
      rw [sum_insert hj, Function.update_self]
      congr 1
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    generalize ∑ i ∈ S, (t i - n i) • b i = w at *
    have nv : ∀ e : ℝ, ‖e • b j + w‖ ^ 2 = e ^ 2 * ‖b j‖ ^ 2 + 2 * e * inner ℝ (b j) w + ‖w‖ ^ 2 := by
      intro e
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]; ring
    have f0 := Int.floor_le (t j)
    have f1 := Int.lt_floor_add_one (t j)
    by_contra hc
    push Not at hc
    have a := hc (Function.update n j ⌊t j⌋)
    have a' := hc (Function.update n j (⌊t j⌋ + 1))
    rw [key, nv, sum_insert hj] at a a'
    push_cast at a'
    rw [show t j - (⌊t j⌋ + 1) = t j - ⌊t j⌋ - 1 by ring] at a'
    have s0 : 0 ≤ t j - ⌊t j⌋ := by linarith
    have s1 : 0 < 1 - (t j - ⌊t j⌋) := by linarith
    generalize t j - ⌊t j⌋ = s at *
    have := mul_lt_mul_of_pos_left a s1
    have := mul_le_mul_of_nonneg_left a'.le s0
    nlinarith [mul_nonneg (sq_nonneg (2 * s - 1)) (sq_nonneg ‖b j‖)]

/-- volume of an ellipsoid with squared axes a2. -/
theorem vol_ell (a2 : Pl → ℝ) (h : ∀ v, 0 < a2 v) :
    volume {x : EuclideanSpace ℝ Pl | ∑ v, x v ^ 2 / a2 v ≤ 1}
      ≤ ENNReal.ofReal (Real.sqrt (∏ v, a2 v)) * volume (Metric.closedBall (0 : EuclideanSpace ℝ Pl) 1) := by
  classical
  let L := Matrix.toLpLin 2 2 (Matrix.diagonal fun v => Real.sqrt (a2 v))
  have hd : |LinearMap.det L| = Real.sqrt (∏ v, a2 v) := by
    have : LinearMap.det L = ∏ v, Real.sqrt (a2 v) := by
      simp only [L]
      rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
    rw [this, ← Real.sqrt_prod _ (fun v _ => (h v).le), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hd, ← Measure.addHaar_image_linearMap]
  apply measure_mono
  intro x hx
  refine ⟨WithLp.toLp 2 fun v => x v / Real.sqrt (a2 v), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_one]
    simpa [div_pow, Real.sq_sqrt (h _).le] using hx
  · ext v
    have := Real.sqrt_pos.mpr (h v)
    simp [L, Matrix.mulVec_diagonal]; field_simp

/-- packing form of the row count: points p of the ellipsoid (p_v² ≤ A2_v e_v, Σ e ≤ 1, mean A2 ≤ A²), disjoint
translates of a cell F inside the r-ball: #points · vol F ≤ (A+r)^n kap_n. -/
theorem packing (A2 : Pl → ℝ) (h0 : ∀ v, 0 ≤ A2 v) (A r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (h : ∑ v, A2 v ≤ Fintype.card Pl * A ^ 2) (S : Finset (EuclideanSpace ℝ Pl))
    (hS : ∀ p ∈ S, ∃ e : Pl → ℝ, (∀ v, 0 ≤ e v ∧ p v ^ 2 ≤ A2 v * e v) ∧ ∑ v, e v ≤ 1)
    (F : Set (EuclideanSpace ℝ Pl)) (mF : MeasurableSet F) (hF : ∀ y ∈ F, ‖y‖ ≤ r)
    (dj : ∀ p ∈ S, ∀ p' ∈ S, ∀ y ∈ F, ∀ y' ∈ F, p + y = p' + y' → p = p') :
    S.card * volume F ≤ ENNReal.ofReal ((A + r) ^ Fintype.card Pl) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ Pl) 1) := by
  have ht : 0 < r / A := by positivity
  have b := best_t A2 h0 A r hA hr h
  set t := r / A
  have e1 : volume (⋃ p ∈ S, (fun x => -p + x) ⁻¹' F) = S.card * volume F := by
    rw [measure_biUnion_finset]
    · simp
    · intro p hp p' hp' hne
      rw [Function.onFun, Set.disjoint_left]
      intro x h1 h2
      exact hne (dj p hp p' hp' _ h1 _ h2 (by simp))
    · exact fun p _ => measurable_const_add _ mF
  rw [← e1]
  refine le_trans (measure_mono ?_) ((vol_ell (fun v => (1 + t) * A2 v + (1 + 1 / t) * r ^ 2)
    (fun v => by have := h0 v; positivity)).trans ?_)
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_preimage] at hx
    obtain ⟨p, hp, hy⟩ := hx
    obtain ⟨e, he, hs⟩ := hS p hp
    have ny := pow_le_pow_left₀ (norm_nonneg _) (hF _ hy) 2
    rw [EuclideanSpace.real_norm_sq_eq] at ny
    have step : ∀ v, x v ^ 2 / ((1 + t) * A2 v + (1 + 1 / t) * r ^ 2)
        ≤ e v / (1 + t) + (-p + x) v ^ 2 / ((1 + 1 / t) * r ^ 2) := fun v => by
      have := titu (p v) ((-p + x) v) (A2 v) (e v) (1 + t) ((1 + 1 / t) * r ^ 2) (h0 v) (he v).1
        (by positivity) (by positivity) (he v).2
      simpa using this
    refine (sum_le_sum fun v _ => step v).trans ?_
    rw [sum_add_distrib, ← sum_div, ← sum_div]
    have : 1 / (1 + t) + r ^ 2 / ((1 + 1 / t) * r ^ 2) = 1 := by field_simp; ring
    refine le_trans ?_ this.le; gcongr
  · gcongr
    rw [← pow_mul, mul_comm 2, pow_mul] at b
    exact Real.sqrt_le_iff.mpr ⟨by positivity, b⟩

/-- a cell of full covolume inside the r-ball, r the covering radius of a countable Λ. -/
theorem cell (Λ : AddSubgroup (EuclideanSpace ℝ Pl)) [Countable Λ] (r : ℝ)
    (cov : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ r) (F0 : Set (EuclideanSpace ℝ Pl)) (m0 : MeasurableSet F0)
    (u0 : ∀ x ∈ F0, ∀ x' ∈ F0, x - x' ∈ Λ → x = x') :
    ∃ F, MeasurableSet F ∧ (∀ y ∈ F, ‖y‖ ≤ r) ∧ (∀ y ∈ F, ∀ y' ∈ F, y - y' ∈ Λ → y = y') ∧
      volume F = volume F0 := by
  obtain ⟨e, he⟩ := exists_surjective_nat Λ
  let D := disjointed fun n => Metric.closedBall (e n : EuclideanSpace ℝ Pl) r
  have mD : ∀ n, MeasurableSet (F0 ∩ D n) := fun n =>
    m0.inter (MeasurableSet.disjointed (fun _ => measurableSet_closedBall) n)
  let G := fun n => (fun y => (e n : EuclideanSpace ℝ Pl) + y) ⁻¹' (F0 ∩ D n)
  have mG : ∀ n, MeasurableSet (G n) := fun n => measurable_const_add _ (mD n)
  have key : ∀ n m y y', y ∈ G n → y' ∈ G m → y - y' ∈ Λ → n = m ∧ y = y' := by
    intro n m y y' h h' hl
    have e1 : (e n : EuclideanSpace ℝ Pl) + y = e m + y' := u0 _ h.1 _ h'.1 (by
      rw [add_sub_add_comm]; exact Λ.add_mem (Λ.sub_mem (e n).2 (e m).2) hl)
    have : n = m := by
      by_contra hne
      have h2 : (e n : EuclideanSpace ℝ Pl) + y ∈ D m := e1 ▸ h'.2
      exact Set.disjoint_left.mp (disjoint_disjointed _ hne) h.2 h2
    subst this
    exact ⟨rfl, add_left_cancel e1⟩
  refine ⟨⋃ n, G n, MeasurableSet.iUnion mG, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    simpa using disjointed_subset _ n hn.2
  · intro y hy y' hy' hl
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy'
    exact (key n m y y' hn hm hl).2
  · rw [measure_iUnion (fun n m hne => Set.disjoint_left.mpr fun y h h' =>
      hne (key n m y y h h' (by simp)).1) mG]
    simp only [G, measure_preimage_add]
    rw [← measure_iUnion (fun n m hne => ((disjoint_disjointed _ hne).mono
      Set.inter_subset_right Set.inter_subset_right)) mD, ← Set.inter_iUnion, iUnion_disjointed]
    congr 1
    refine Set.inter_eq_left.mpr fun x _ => ?_
    obtain ⟨l, hl, h⟩ := cov x
    obtain ⟨n, hn⟩ := he ⟨l, hl⟩
    exact Set.mem_iUnion.mpr ⟨n, by simpa [hn, dist_eq_norm] using h⟩

/-- one row: #(Λ ∩ ellipsoid) · covol(Λ) ≤ kap_n (A+r)^n; Λ = J/q, covol = 1/[J/q : R]. -/
theorem lattice_count (A2 : Pl → ℝ) (h0 : ∀ v, 0 ≤ A2 v) (A r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (h : ∑ v, A2 v ≤ Fintype.card Pl * A ^ 2)
    (Λ : AddSubgroup (EuclideanSpace ℝ Pl)) [Countable Λ]
    (cov : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ r) (F0 : Set (EuclideanSpace ℝ Pl)) (m0 : MeasurableSet F0)
    (u0 : ∀ x ∈ F0, ∀ x' ∈ F0, x - x' ∈ Λ → x = x') (S : Finset (EuclideanSpace ℝ Pl))
    (hS : ∀ p ∈ S, p ∈ Λ ∧
      ∃ e : Pl → ℝ, (∀ v, 0 ≤ e v ∧ p v ^ 2 ≤ A2 v * e v) ∧ ∑ v, e v ≤ 1) :
    S.card * volume F0 ≤ ENNReal.ofReal ((A + r) ^ Fintype.card Pl) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ Pl) 1) := by
  obtain ⟨F, m, b, u, e⟩ := cell Λ r cov F0 m0 u0
  rw [← e]
  refine packing A2 h0 A r hA hr h S (fun p hp => (hS p hp).2) F m b ?_
  intro p hp p' hp' y hy y' hy' eq
  have : y - y' = p' - p := by rw [sub_eq_sub_iff_add_eq_add, add_comm y, eq]
  have := u y hy y' hy' (this ▸ Λ.sub_mem (hS p' hp').1 (hS p hp).1)
  subst this
  exact add_right_cancel eq

/-- G<a,w> is uniform on the ideal J generated by the entries of w (G a unit of R_q). -/
theorem uniform_ideal {Q N : Type*} [CommRing Q] [Fintype N] (G : Qˣ) (w : N → Q) :
    (∀ a : N → Q, G * ∑ k, a k * w k ∈ Ideal.span (Set.range w)) ∧
    ∀ y ∈ Ideal.span (Set.range w), Nat.card {a : N → Q // G * ∑ k, a k * w k = y}
      * Nat.card (Ideal.span (Set.range w)) = Nat.card (N → Q) := by
  let φ : (N → Q) →+ Q :=
    { toFun := fun a => G * ∑ k, a k * w k
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul, sum_add_distrib, mul_add] }
  have rg : ∀ y, y ∈ φ.range ↔ y ∈ Ideal.span (Set.range w) := by
    intro y
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun k => G * a k, by simp [φ, mul_sum, mul_assoc]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨fun k => (G⁻¹ : Qˣ) * a k, by simp [φ, mul_sum, ← mul_assoc]⟩
  refine ⟨fun a => (rg _).mp ⟨a, rfl⟩, fun y hy => ?_⟩
  obtain ⟨a0, rfl⟩ := (rg y).mpr hy
  have e1 : Nat.card {a : N → Q // G * ∑ k, a k * w k = φ a0} = Nat.card φ.ker :=
    Nat.card_congr ((Equiv.subRight a0).subtypeEquiv fun a => by
      rw [AddMonoidHom.mem_ker, Equiv.subRight_apply, map_sub, sub_eq_zero]; rfl)
  rw [e1, ← Nat.card_congr (Equiv.subtypeEquivRight rg), mul_comm,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
end row_geometry
#print axioms rankin
#print axioms ellipsoid
#print axioms best_t
#print axioms covering
#print axioms packing
#print axioms lattice_count
#print axioms uniform_ideal
end OpeningCounts
