import Stateless.Statement.Attempt
/-! # A uniform view rarely passes the test

The first and third parts of the test ask every coefficient of a uniform view to lie in a window, one coordinate at a
time, and the second part only removes views. So the views that pass lie in a product set, and its share of all views is
an exact count: about `0.1533`, whatever the nonce, `t` and the challenge, even a challenge that depends on the view. -/
noncomputable section
namespace Stateless
open Classical Finset Common
open Nunatak (View)
open scoped ENNReal

/-- The values of `F_q` whose representative lies in `[lo, hi)`. -/
def window (lo hi : ℕ) : Finset Fq := univ.filter fun x => lo ≤ x.val ∧ x.val < hi

theorem card_window (lo hi : ℕ) (h2 : hi ≤ q) : (window lo hi).card = hi - lo := by
  have : (window lo hi).map ⟨ZMod.val, ZMod.val_injective q⟩ = Ico lo hi := by
    ext y
    simp only [window, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro h
      exact ⟨(y : Fq), by rw [ZMod.val_cast_of_lt (by omega)]; exact h, ZMod.val_cast_of_lt (by omega)⟩
  rw [← card_map, this, Nat.card_Ico]

/-- The views whose every `ψ'` passes (T1) and whose every `ψ` passes (T3). -/
@[irreducible] def windowed : Finset View :=
  univ ×ˢ (Fintype.piFinset fun _ => window 3728 (q - 3728)) ×ˢ (Fintype.piFinset fun _ => window 1696 (q - 1632))

theorem mem_windowed {t : Vec 6 Fq} {c : Fin 256 → ℤ} {v : View} (h : Passes t c v) : v ∈ windowed := by
  unfold windowed
  simp only [mem_product, mem_univ, Fintype.mem_piFinset, window, mem_filter, true_and]
  exact ⟨h.1.1, h.2⟩

theorem card_windowed : windowed.card = 16 ^ 1536 * ((q - 7456) ^ 1536 * (q - 3328) ^ 1280) := by
  unfold windowed
  simp only [card_product, card_univ, Fintype.card_piFinset, prod_const, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  rw [card_window _ _ (by norm_num), card_window _ _ (by norm_num)]
  norm_num

theorem card_view : Fintype.card View = 16 ^ 1536 * (q ^ 1536 * q ^ 1280) := by
  simp only [View, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The exact count behind the bound: `100 (q - 7456)^1536 (q - 3328)^1280 ≤ 19 q^2816`. -/
theorem count_le : windowed.card * 100 ≤ Fintype.card View * 19 := by
  rw [card_windowed, card_view]
  set_option exponentiation.threshold 4096 in decide

/-- **Rare.** A uniform view passes the test with chance under `19/100`, for any challenge, even one that the view
fixes. -/
theorem rare : prep.Rare := by
  intro k g t cf
  have sub : {v | prep.Passes k g t (cf v) v} ⊆ (windowed : Set View) := fun v h => Finset.mem_coe.2 (mem_windowed h)
  calc (unif View).toOuterMeasure {v | prep.Passes k g t (cf v) v}
      ≤ (unif View).toOuterMeasure (windowed : Set View) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_indicator_of_subset sub (fun _ => zero_le) x
    _ = (windowed.card : ℝ≥0∞) / Fintype.card View := by
        rw [PMF.toOuterMeasure_uniformOfFintype_apply]
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
    _ ≤ 19 / 100 := by
        have h0 : (Fintype.card View : ℝ≥0∞) ≠ 0 := by rw [card_view]; positivity
        rw [ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _), mul_comm (19 / 100 : ℝ≥0∞), ← mul_div_assoc,
          ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
        exact_mod_cast count_le
end Stateless
