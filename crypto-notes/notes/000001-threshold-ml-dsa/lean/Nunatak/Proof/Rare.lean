import Nunatak.Statement.Attempt
/-! # A uniform view rarely passes the test

The first and third parts of the test ask every coefficient of a uniform view to lie in a window, one coordinate at a
time, and the second part only removes views. So the views that pass lie in a product set, and its share of all views is
an exact count: about `0.1563`, whatever `t` and the challenge, even a challenge that depends on the view. -/
noncomputable section
namespace Nunatak
open Classical Finset Common
open scoped ENNReal

/-- The values of `F_q` whose representative lies in `[a, q - a)`. -/
def inner (a : ℕ) : Finset Fq := univ.filter fun x => a ≤ x.val ∧ x.val < q - a

theorem card_inner (a : ℕ) (ha : 2 * a ≤ q) : (inner a).card = q - 2 * a := by
  have : (inner a).map ⟨ZMod.val, ZMod.val_injective q⟩ = Ico a (q - a) := by
    ext y
    simp only [inner, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro h
      exact ⟨(y : Fq), by rw [ZMod.val_cast_of_lt (by omega)]; exact h, ZMod.val_cast_of_lt (by omega)⟩
  rw [← card_map, this, Nat.card_Ico]; omega

/-- The views whose every `ψ'` passes (T1) and whose every `ψ` passes (T3). -/
@[irreducible] def windowed : Finset View := univ ×ˢ (Fintype.piFinset fun _ => inner 3648) ×ˢ (Fintype.piFinset fun _ => inner 1696)

theorem mem_windowed {t : Vec 6 Fq} {c : Fin 256 → ℤ} {v : View} (h : Passes t c v) : v ∈ windowed := by
  unfold windowed
  simp only [mem_product, mem_univ, Fintype.mem_piFinset, inner, mem_filter, true_and]
  exact ⟨h.1, h.2.2⟩

theorem card_windowed : windowed.card = 16 ^ 1536 * ((q - 7296) ^ 1536 * (q - 3392) ^ 1280) := by
  unfold windowed
  simp only [card_product, card_univ, Fintype.card_piFinset, prod_const, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  rw [card_inner _ (by norm_num), card_inner _ (by norm_num)]

theorem card_view : Fintype.card View = 16 ^ 1536 * (q ^ 1536 * q ^ 1280) := by
  simp only [View, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The exact count behind the bound: `1000 (q - 7296)^1536 (q - 3392)^1280 ≤ 157 q^2816`. -/
theorem count_le : windowed.card * 1000 ≤ Fintype.card View * 157 := by
  rw [card_windowed, card_view]
  set_option exponentiation.threshold 4096 in decide

/-- A uniform view passes the test with chance under `0.157`, for any challenge, even one that the view fixes. -/
theorem passes_le (t : Vec 6 Fq) (cf : View → Fin 256 → ℤ) :
    (unif View).toOuterMeasure {v | Passes t (cf v) v} ≤ 157 / 1000 := by
  have sub : {v | Passes t (cf v) v} ⊆ (windowed : Set View) := fun v h => Finset.mem_coe.2 (mem_windowed h)
  calc (unif View).toOuterMeasure {v | Passes t (cf v) v}
      ≤ (unif View).toOuterMeasure (windowed : Set View) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_indicator_of_subset sub (fun _ => zero_le) x
    _ = (windowed.card : ℝ≥0∞) / Fintype.card View := by
        rw [PMF.toOuterMeasure_uniformOfFintype_apply]
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
    _ ≤ 157 / 1000 := by
        have h0 : (Fintype.card View : ℝ≥0∞) ≠ 0 := by rw [card_view]; positivity
        rw [ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _), mul_comm (157 / 1000 : ℝ≥0∞), ← mul_div_assoc,
          ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
        exact_mod_cast count_le

theorem le_fifth : (157 / 1000 : ℝ≥0∞) ≤ 1 / 5 :=
  calc (157 / 1000 : ℝ≥0∞) ≤ 200 / 1000 := ENNReal.div_le_div_right (by exact_mod_cast (by norm_num : (157 : ℕ) ≤ 200)) _
    _ = 1 / 5 := by
      rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num

theorem mem_windowed' {v : View} (h : (∀ k, 3648 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - 3648) ∧
    ∀ i, 1696 ≤ (v.2.2 i).val ∧ (v.2.2 i).val < q - 1696) : v ∈ windowed := by
  unfold windowed
  simp only [mem_product, mem_univ, Fintype.mem_piFinset, inner, mem_filter, true_and]
  exact ⟨h.1, h.2⟩

theorem rare : Rare := by
  have sub : {v : View | (∀ k, 3648 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - 3648) ∧
      ∀ i, 1696 ≤ (v.2.2 i).val ∧ (v.2.2 i).val < q - 1696} ⊆ (windowed : Set View) :=
    fun v h => Finset.mem_coe.2 (mem_windowed' h)
  calc _ ≤ (unif View).toOuterMeasure (windowed : Set View) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_indicator_of_subset sub (fun _ => zero_le) x
    _ = (windowed.card : ℝ≥0∞) / Fintype.card View := by
        rw [PMF.toOuterMeasure_uniformOfFintype_apply]
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
    _ ≤ 157 / 1000 := by
        have h0 : (Fintype.card View : ℝ≥0∞) ≠ 0 := by rw [card_view]; positivity
        rw [ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _), mul_comm (157 / 1000 : ℝ≥0∞), ← mul_div_assoc,
          ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
        exact_mod_cast count_le
    _ ≤ 16 / 100 := by
        calc (157 / 1000 : ℝ≥0∞) ≤ 160 / 1000 :=
              ENNReal.div_le_div_right (by exact_mod_cast (by norm_num : (157 : ℕ) ≤ 160)) _
          _ = 16 / 100 := by
              rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
              norm_num
end Nunatak
