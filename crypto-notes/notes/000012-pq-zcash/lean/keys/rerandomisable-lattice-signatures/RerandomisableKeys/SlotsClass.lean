import RerandomisableKeys.SlotsNorm
/-! Lemma 3 by the points of one class in the box: (c), and (b) through a short vector of the ideal. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset Matrix
open MeasureTheory ProbabilityTheory
variable {N K : ℕ} [NeZero N] {S : Finset (Fin 256)}
/-- the points of the box in the class of b -/
noncomputable def cls (N : ℕ) (S : Finset (Fin 256)) (b : Fin 256 → ℤ) : Finset (Fin 256 → Fin N) :=
  univ.filter fun a => ∀ s ∈ S, slotOf b s = slotOf (fun i => (a i : ℕ)) s
theorem col_nonneg : 0 ≤ col N S := avg_nonneg fun _ => ind_nonneg _
theorem col_le {c : ℝ} (h : ∀ b, (cls N S b).card ≤ c) : col N S ≤ c / N ^ 256 := by
  rw [col, Pr, avg_prod]
  refine avg_le fun b => (Pr_eq _).trans_le ?_
  rw [show (Fintype.card (Fin 256 → Fin N) : ℝ) = N ^ 256 by simp]
  exact div_le_div_of_nonneg_right (by convert h (fun i => (b i : ℕ)); ext; simp [cls]) (by positivity)
/-- (c): a cube of side m holds at most one point of a class -/
theorem col_c {m : ℕ} (c : (256 * m ^ 2) ^ 128 < q ^ S.card) : col N S ≤ ((N / (m + 1) + 1) ^ 256 : ℕ) / N ^ 256 := col_le fun b => by
  have := card_le_card_of_injOn (s := cls N S b) (t := univ)
    (fun a i => (⟨a i / (m + 1), Nat.lt_succ_of_le (Nat.div_le_div_right (a i).2.le)⟩ : Fin (N / (m + 1) + 1))) (by simp) fun a ha a' ha' e => by
      simp only [cls, coe_filter, mem_univ, true_and, Set.mem_setOf] at ha ha'
      have := short_zero (a := (fun i => ((a i : ℕ) : ℤ)) - fun i => ((a' i : ℕ) : ℤ)) (m := m) (fun i => by
        have e := Fin.mk.inj (congrFun e i)
        have := Nat.div_add_mod (a i) (m + 1); have := Nat.div_add_mod (a' i) (m + 1)
        have := Nat.mod_lt (a i) m.add_one_pos; have := Nat.mod_lt (a' i) m.add_one_pos
        rw [e] at *; simp only [Pi.sub_apply, abs_le]; omega) (fun s h => by rw [slotOf_sub, ← ha s h, ← ha' s h, sub_self]) c
      exact funext fun i => Fin.ext (by simpa [sub_eq_zero] using congrFun this i)
  exact_mod_cast by simpa using this
/-- a short vector of the ideal, by the pigeonhole principle -/
theorem short_vec {k m : ℕ} (k0 : k ≤ 256) (c : q ^ S.card < (m + 1) ^ k) :
    ∃ u : Fin 256 → ℤ, u ≠ 0 ∧ (∀ s ∈ S, slotOf u s = 0) ∧ ∑ i, u i ^ 2 ≤ k * m ^ 2 := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 256))) (n := k) (by simpa)
  obtain ⟨x, hx, y, hy, n, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := Fintype.piFinset fun i => Icc (0 : ℤ) (if i ∈ T then m else 0))
    (t := (univ : Finset (S → Fq))) (f := fun a s => slotOf a s) (by simpa [apply_ite, prod_ite, hT, Int.toNat_add_nat] using c) (by simp)
  refine ⟨x - y, sub_ne_zero.2 n, fun s h => by rw [slotOf_sub, sub_eq_zero]; exact congrFun e ⟨s, h⟩, ?_⟩
  refine (sum_le_sum (g := fun i => if i ∈ T then (m : ℤ) ^ 2 else 0) fun i _ => ?_).trans (by simp [hT])
  have := mem_Icc.1 (Fintype.mem_piFinset.1 hx i); have := mem_Icc.1 (Fintype.mem_piFinset.1 hy i)
  rw [Pi.sub_apply]; split_ifs at * <;> nlinarith
/-- Hoeffding's lemma on two points -/
theorem two_point {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a : ℝ) : (1 - θ) * Real.exp (a * θ) + θ * Real.exp (a * (θ - 1)) ≤ Real.exp (a ^ 2 / 8) := by
  let μ : Measure ℝ := ENNReal.ofReal (1 - θ) • .dirac θ + ENNReal.ofReal θ • .dirac (θ - 1)
  have I (f : ℝ → ℝ) : ∫ x, f x ∂μ = (1 - θ) * f θ + θ * f (θ - 1) := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp)) ((integrable_dirac (by simp)).smul_measure (by simp))]
    simp [integral_smul_measure, h0, h1]
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ← ENNReal.ofReal_add, h0, h1]⟩
  have := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := id) (a := θ - 1) (b := θ) aemeasurable_id
    (by simp [μ, ae_add_measure_iff, Measure.ae_smul_measure]) (by rw [I]; simp; ring)).mgf_le a
  rw [mgf, I] at this
  exact this.trans_eq (by simp; ring)
/-- rounding: the coordinates of t can be rounded so that M (t - k) is small in every coordinate -/
theorem round_small (M : Matrix (Fin 256) (Fin 256) ℝ) {U P : ℝ} (P0 : 0 < P) (U0 : 0 < U) (h : ∀ i, ∑ k, M i k ^ 2 ≤ U) (c : 78 * U ≤ 25 * P ^ 2) (t : Fin 256 → ℝ) :
    ∃ k : Fin 256 → ℤ, ∀ i, |(M *ᵥ fun j => t j - k j) i| < P := by
  let w (j) (b : Bool) : ℝ := if b then Int.fract (t j) else 1 - Int.fract (t j)
  let f (j) (b : Bool) : ℝ := if b then Int.fract (t j) - 1 else Int.fract (t j)
  have w0 (j b) : 0 ≤ w j b := by cases b <;> simp [w, Int.fract_nonneg, (Int.fract_lt_one _).le]
  have mgf (i) (l : ℝ) : ∑ e : Fin 256 → Bool, (∏ j, w j (e j)) * Real.exp (l * (M *ᵥ fun j => f j (e j)) i) ≤ Real.exp (l ^ 2 * U / 8) := by
    simp only [mulVec, dotProduct, mul_sum, Real.exp_sum, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun j b => w j b * Real.exp (l * (M i j * f j b))]
    refine (prod_le_prod₀ (g := fun j => Real.exp ((l * M i j) ^ 2 / 8)) (fun j _ => sum_nonneg fun b _ => mul_nonneg (w0 j b) (Real.exp_nonneg _)) fun j _ => ?_).trans ?_
    · simpa [w, f, add_comm, mul_assoc] using two_point (Int.fract_nonneg (t j)) (Int.fract_lt_one _).le (l * M i j)
    · rw [← Real.exp_sum]; simp only [mul_pow, ← sum_div, ← mul_sum]; gcongr; exact h i
  have w1 : ∑ e : Fin 256 → Bool, ∏ j, w j (e j) = 1 := by rw [← Fintype.prod_sum]; simp [w]
  let l := 4 * P / U
  let Φ (e : Fin 256 → Bool) := ∑ i, Real.exp (l * |(M *ᵥ fun j => f j (e j)) i|)
  have : ∑ e, (∏ j, w j (e j)) * Φ e ≤ ∑ e : Fin 256 → Bool, (∏ j, w j (e j)) * (512 * Real.exp (l ^ 2 * U / 8)) := by
    rw [← sum_mul, w1]; simp only [Φ, mul_sum]; rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (2 * Real.exp (l ^ 2 * U / 8)) fun i _ => ?_).trans_eq (by simp; ring)
    have := mgf i (-l); rw [neg_sq] at this
    refine le_trans ?_ ((add_le_add (mgf i l) this).trans_eq (two_mul _).symm)
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => w0 _ _)
    cases abs_choice ((M *ᵥ fun j => f j (e j)) i) <;> simp [*, Real.exp_nonneg]
  obtain ⟨e, he⟩ : ∃ e, Φ e ≤ 512 * Real.exp (l ^ 2 * U / 8) := by
    by_contra! n
    obtain ⟨e, -, p⟩ := exists_ne_zero_of_sum_ne_zero (w1.trans_ne one_ne_zero)
    replace p := (prod_nonneg fun j _ => w0 j (e j)).lt_of_ne' p
    exact this.not_gt (sum_lt_sum (fun e _ => mul_le_mul_of_nonneg_left (n e).le (prod_nonneg fun j _ => w0 _ _))
      ⟨e, by simp, mul_lt_mul_of_pos_left (n e) p⟩)
  refine ⟨fun j => ⌊t j⌋ + if e j then 1 else 0, fun i => ?_⟩
  rw [show (fun j => t j - (⌊t j⌋ + if e j then 1 else 0 : ℤ)) = fun j => f j (e j) from funext fun j => by cases e j <;> simp [f, ← sub_sub]]
  have x : 512 < Real.exp (156 / 25) := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num), show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have := ((single_le_sum (fun i _ => Real.exp_nonneg _) (mem_univ i)).trans he).trans_lt (mul_lt_mul_of_pos_right x (Real.exp_pos _))
  rw [← Real.exp_add, Real.exp_lt_exp] at this
  refine lt_of_mul_lt_mul_left (this.trans_le ?_) (show 0 ≤ l by positivity)
  simp only [l]; field_simp; nlinarith
/-- every class has a point of sup norm at most p -/
theorem small_rep {u : Fin 256 → ℤ} {U p : ℕ} (u0 : u ≠ 0) (z : ∀ s ∈ S, slotOf u s = 0) (h : ∑ i, u i ^ 2 ≤ U) (U0 : 0 < U) (c : 78 * U ≤ 25 * (p + 1) ^ 2) (d : S → Fq) :
    ∃ y : Fin 256 → ℤ, (∀ i, |y i| ≤ p) ∧ ∀ s : S, slotOf y s = d s := by
  obtain ⟨x, hx⟩ := (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 vand_ne.isUnit)) fun s => if h : s ∈ S then d ⟨s, h⟩ else 0
  let M := (Int.castRingHom ℝ).mapMatrix (mulM u)
  obtain ⟨t, ht⟩ := (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (Ne.isUnit (by rw [← RingHom.map_det]; simpa using det_ne u0)))) fun i => ((x i).cast : ℤ)
  obtain ⟨k, hk⟩ := round_small M (U := U) (P := p + 1) (by positivity) (by positivity)
    (fun i => by rw [← mulM_row u i] at h; simp only [M]; simpa using (Int.cast_le (R := ℝ)).2 h) (by exact_mod_cast c) t
  refine ⟨(fun i => (x i).cast) - mulM u *ᵥ k, fun i => ?_, fun s => ?_⟩
  · have := hk i
    rw [show (fun j => t j - k j) = t - fun j => (k j : ℝ) from rfl, mulVec_sub, ht, Pi.sub_apply, show (M *ᵥ fun j => (k j : ℝ)) i = (mulM u *ᵥ k) i by simp [M, mulVec, dotProduct]] at this
    exact Int.le_of_lt_add_one (by exact_mod_cast this)
  · rw [slotOf_sub, show slotOf (mulM u *ᵥ k) s = slotOf u s * slotOf k s from mulVec_eval (ω_256 s) u k, z s s.2, zero_mul, sub_zero]
    simpa [slotOf, mulVec, dotProduct, mul_comm] using congrFun hx s
/-- (b): the small points of all classes, moved by the points of one class, are distinct points of a box of side N + 2 p -/
theorem col_b {k m p : ℕ} (k0 : k ≤ 256) (c : q ^ S.card < (m + 1) ^ k) (U0 : 0 < k * m ^ 2) (c' : 78 * (k * m ^ 2) ≤ 25 * (p + 1) ^ 2) :
    col N S ≤ ((N + 2 * p) ^ 256 : ℕ) / q ^ S.card / N ^ 256 := col_le fun b => by
  obtain ⟨u, u0, z, h⟩ := short_vec k0 c
  choose y hy hd using small_rep u0 z (by exact_mod_cast h) U0 c'
  have := card_le_card_of_injOn (s := cls N S b ×ˢ univ) (t := Fintype.piFinset fun _ => Ico (-p : ℤ) (N + p))
    (fun r => (fun i => ((r.1 i : ℕ) : ℤ)) + y r.2)
    (fun r _ => mem_coe.2 (Fintype.mem_piFinset.2 fun i => by have := abs_le.1 (hy r.2 i); have := (r.1 i).2; simp only [mem_Ico, Pi.add_apply]; omega))
    fun r hr r' hr' e => by
      simp only [cls, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf] at hr hr'
      have e2 : r.2 = r'.2 := funext fun s => by simpa [slotOf_add, hd, ← hr.1 s s.2, ← hr'.1 s s.2] using congrArg (slotOf · s) e
      exact Prod.ext (funext fun i => Fin.ext (by simpa [e2] using congrFun e i)) e2
  rw [le_div_iff₀ (by positivity)]
  rw [Fintype.card_piFinset, prod_const, Int.card_Ico, show (N + p - -p : ℤ).toNat = N + 2 * p by omega] at this
  exact_mod_cast by simpa using this
end EitherOrderSigning.ManyMessageSet.Slots
