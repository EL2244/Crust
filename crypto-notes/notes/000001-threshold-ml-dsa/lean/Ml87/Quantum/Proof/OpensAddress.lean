import Ml87.Quantum.Proof.OpensAddressPair
-- A copy of `Quantum.Proof.OpensAddress` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bounds of a step at an unshown address -/
noncomputable section
namespace Quantum.Opened.Addr
open Classical Finset Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
variable {Y J K C B B' : Type} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B']

variable {ι : Type}
/-- The root of a sum of squares. -/
def rt (S : Finset ι) (x : ι → ℝ) : ℝ := √(∑ i ∈ S, x i ^ 2)
theorem rt_add (S : Finset ι) (a d : ι → ℝ) : rt S (fun i => a i + d i) ≤ rt S a + rt S d := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt S a d
  have ea : rt S a ^ 2 = ∑ i ∈ S, a i ^ 2 := Real.sq_sqrt (by positivity)
  have ed : rt S d ^ 2 = ∑ i ∈ S, d i ^ 2 := Real.sq_sqrt (by positivity)
  have e : ∑ i ∈ S, (a i + d i) ^ 2 = ∑ i ∈ S, a i ^ 2 + 2 * ∑ i ∈ S, a i * d i + ∑ i ∈ S, d i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, add_sq, ea, ed]
  unfold rt; linarith
theorem rt_mono {S : Finset ι} {x a : ι → ℝ} (h : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ a i) : rt S x ≤ rt S a :=
  Real.sqrt_le_sqrt (sum_le_sum fun i hi => pow_le_pow_left₀ (h i hi).1 (h i hi).2 2)
theorem rt_mul (S : Finset ι) {r : ℝ} (hr : 0 ≤ r) (x : ι → ℝ) : rt S (fun i => r * x i) = r * rt S x := by
  simp only [rt, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
theorem sum_pairs (j : J) (f : Finset J → ℝ) :
    ∑ T, f T = ∑ T ∈ univ.filter (j ∉ ·), (f T + f (insert j T)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (j ∉ ·)]
  congr 1
  refine sum_nbij' (fun T => T.erase j) (fun T => insert j T) (fun T _ => by simp) (fun T _ => by simp)
    (fun T h => insert_erase (by simpa using h)) (fun T h => erase_insert (by simpa using h)) fun T h => ?_
  rw [insert_erase (by simpa using h)]
/-- The weight of the pair of T and T with j, on the sets that meet p. -/
def two (j : J) (p : Finset J → Prop) (Φ : Fam J K Y B) (T : Finset J) : ℝ :=
  (if p T then sq (Φ T) else 0) + if p (insert j T) then sq (Φ (insert j T)) else 0
theorem two_nonneg (j : J) (p : Finset J → Prop) (Φ : Fam J K Y B) (T) : 0 ≤ two j p Φ T :=
  add_nonneg (by split_ifs; exacts [sq_nonneg' _, le_rfl]) (by split_ifs; exacts [sq_nonneg' _, le_rfl])
theorem fn_eq (j : J) (p : Finset J → Prop) (Φ : Fam J K Y B) :
    fn p Φ = rt (univ.filter (j ∉ ·)) fun T => √(two j p Φ T) := by
  rw [fn, sum_pairs j, rt]
  exact congrArg _ (sum_congr rfl fun T _ => (Real.sq_sqrt (two_nonneg j p Φ T)).symm)
theorem two_mem {j : J} (Φ : Fam J K Y B) {T : Finset J} (h : j ∉ T) : √(two j (j ∈ ·) Φ T) = nm (Φ (insert j T)) := by
  simp [two, h, nm]
theorem two_all (j : J) (Φ : Fam J K Y B) (T : Finset J) : two j (fun _ => True) Φ T = sq (Φ T) + sq (Φ (insert j T)) := by
  simp [two]
theorem fn_mem (j : J) (Φ : Fam J K Y B) : fn (j ∈ ·) Φ = rt (univ.filter (j ∉ ·)) fun T => nm (Φ (insert j T)) := by
  rw [fn_eq j, rt, rt]
  exact congrArg _ (sum_congr rfl fun T h => by rw [two_mem Φ (mem_filter.1 h).2])
theorem mem_bound {j : J} {b : ℝ} (hb : 0 ≤ b) {Ψ : Fam J K Y B'} {Φ : Fam J K Y B}
    (h : ∀ T, j ∉ T → nm (Ψ (insert j T)) ≤ nm (Φ (insert j T)) + b * nm (Φ T)) :
    fn (j ∈ ·) Ψ ≤ fn (j ∈ ·) Φ + b * fn (fun _ => True) Φ := by
  rw [fn_mem, fn_mem, fn_eq j, ← rt_mul _ hb]
  refine (rt_mono fun T hT => ⟨nm_nonneg _, (h T (mem_filter.1 hT).2).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hb))⟩).trans (rt_add _ _ _)
  rw [two_all]; linarith [sq_nonneg' (Φ (insert j T))]
theorem all_bound {j : J} {p : Finset J → Prop} (hp : ∀ T, p (insert j T) ↔ p T) {Ψ : Fam J K Y B'} {Φ : Fam J K Y B}
    (h : ∀ T, j ∉ T → sq (Ψ T) + sq (Ψ (insert j T)) ≤ sq (Φ T) + sq (Φ (insert j T))) : fn p Ψ ≤ fn p Φ := by
  rw [fn_eq j, fn_eq j]
  refine rt_mono fun T hT => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
  by_cases a : p T
  · simpa [two, a, hp] using h T (mem_filter.1 hT).2
  · simp [two, a, hp]

variable {c : Ctx J K Y C} {j : J} (hj : j ∉ c.shown) (n : ℕ) (O : Maps J K Y B B') (O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ))
  (Φ : Fam J K Y B) {T : Finset J} (hT : j ∉ T)
include hj hT
theorem real_out : stepR c j O Φ T = E j (ap O (Φ T) + ap O (Φ (insert j T))) := by
  simp only [stepR, if_neg hj, if_neg hT]; rfl
theorem real_in : stepR c j O Φ (insert j T) =
    ap O (Φ T) + ap O (Φ (insert j T)) - E j (ap O (Φ T) + ap O (Φ (insert j T))) := by
  simp only [stepR, if_neg hj, if_pos (mem_insert_self j T), erase_insert hT]; rfl
theorem ideal_out : stepI c j n O O₀ Φ T = if c.ok T then (((1 + 2 * n / Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) •
    (ap (fun _ => O₀) (Φ T) + c.cnd (c.shown ∪ T) (E j (ap O (Φ (insert j T))))) else 0 := by
  simp only [stepI, if_neg hj, if_neg hT, Complex.ofReal_inv]; rfl
theorem ideal_in : stepI c j n O O₀ Φ (insert j T) = if c.ok (insert j T) then (((1 + 2 * n / Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) •
    (ap O (Φ T) + ap O (Φ (insert j T)) - E j (ap O (Φ T) + ap O (Φ (insert j T)))) else 0 := by
  simp only [stepI, if_neg hj, if_pos (mem_insert_self j T), erase_insert hT, Complex.ofReal_inv]; rfl
variable {Φ}
theorem Split.out (h : Split c Φ) : Inv j (Φ T) := inv_of_E (by rw [h.1 T j hj, if_neg hT])
omit hT in
theorem Split.into (h : Split c Φ) : E j (Φ (insert j T)) = 0 := by rw [h.1 _ j hj, if_pos (mem_insert_self j T)]
end Quantum.Opened.Addr

namespace Quantum.Opened
open Classical Finset Addr
theorem address : Address := by
  intro Y J K C B B' _ _ _ _ _ _ c j n O O₀ Φ Φ' ok hj rd sp gd b Ψ Ψ'
  have H : Blocks j b O O₀ := blocks rd
  have hb := H.pos
  have hs : (1 + 2 * n / Fintype.card K : ℝ)⁻¹ = (1 + b ^ 2 / 2)⁻¹ := by
    have : b ^ 2 = 4 * (n / Fintype.card K) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [this]; ring
  obtain ⟨z, o, -, -⟩ := scale hs
  have down (T : Finset J) (a : c.ok (insert j T)) : c.ok T :=
    ok.1 _ _ (Set.union_subset_union_right _ (coe_subset.2 (subset_insert j T))) a
  refine ⟨fun p hp => ⟨all_bound hp fun T hT => ?_, all_bound hp fun T hT => ?_⟩, mem_bound hb fun T hT => ?_,
    mem_bound hb fun T hT => ?_, ?_⟩
  · simp only [Ψ, real_out hj O Φ hT, real_in hj O Φ hT]
    exact pair_real H (Split.out hj hT sp) (Split.into hj sp (T := T))
  · have key := pair_ideal H hs (P := c.cnd (c.shown ∪ T)) (Split.out hj hT gd.1) (Split.into hj gd.1 (T := T)) (cnd_add c _)
      (sq_cnd_le c _) (cnd_fix c _ (fun w a => by simp [ap, gd.2.2.1 T w a])
        fun k y y' a a' e => congrArg O₀ (gd.2.2.2 T k y' y a a' e))
    simp only [Ψ', ideal_out hj n O O₀ Φ' hT, ideal_in hj n O O₀ Φ' hT]
    refine le_trans (add_le_add ?_ ?_) key <;> split_ifs
    exacts [le_rfl, sq_zero.trans_le (sq_nonneg' _), le_rfl, sq_zero.trans_le (sq_nonneg' _)]
  · simp only [Ψ, real_in hj O Φ hT]
    exact pair_rest H (Split.out hj hT sp)
  · simp only [Ψ', ideal_in hj n O O₀ Φ' hT]
    split_ifs
    · rw [nm_smul _ z]
      exact (mul_le_of_le_one_left (nm_nonneg _) o).trans (pair_rest H (Split.out hj hT gd.1))
    · rw [nm_zero]; exact add_nonneg (nm_nonneg _) (mul_nonneg hb (nm_nonneg _))
  · rw [fn_eq j, fn_eq j c.ok, fn_eq j (fun _ => True), fn_mem, fn_mem, mul_add, ← rt_mul _ hb, ← rt_mul _ hb,
      ← rt_mul _ (sq_nonneg b)]
    refine le_trans (rt_mono fun T hT => ⟨Real.sqrt_nonneg _, ?_⟩)
      ((rt_add _ _ _).trans (add_le_add (rt_add _ _ _) (rt_add _ _ _)))
    replace hT := (mem_filter.1 hT).2
    have n1 := mul_nonneg hb (nm_nonneg (Φ (insert j T)))
    have n2 := mul_nonneg hb (nm_nonneg (Φ' (insert j T)))
    rw [two_all]
    by_cases a : c.ok (insert j T)
    · have key := pair_both H hs (P := c.cnd (c.shown ∪ T)) (Split.out hj hT sp) (Split.into hj sp (T := T)) (Split.out hj hT gd.1)
        (Split.into hj gd.1 (T := T)) (nm_cnd_rest c _) (cnd_inv c _ (ok.2 j hj) (inv_E j _))
      simp only [two, if_pos a, if_pos (down T a), Pi.sub_apply, Ψ, Ψ', real_out hj O Φ hT, real_in hj O Φ hT,
        ideal_out hj n O O₀ Φ' hT, ideal_in hj n O O₀ Φ' hT]
      linarith
    · by_cases a' : c.ok T
      · have key := pair_one H hs (u := Φ T) (Split.into hj sp (T := T)) (Split.out hj hT gd.1)
        simp only [two, if_neg a, if_pos a', Pi.sub_apply, Ψ, Ψ', real_out hj O Φ hT, ideal_out hj n O O₀ Φ' hT,
          gd.2.1 _ a, ap_zero, E_zero, cnd_zero, add_zero, sq_zero, nm_zero, mul_zero]
        unfold nm at key ⊢
        linarith
      · simp only [two, if_neg a, if_neg a', add_zero, Real.sqrt_zero]
        positivity
end Quantum.Opened
