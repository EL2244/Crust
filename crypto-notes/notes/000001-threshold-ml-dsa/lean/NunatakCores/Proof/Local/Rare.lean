import NunatakCores.Statement.Attempt
/-! # A uniform view rarely passes

The views that pass lie in a product set, whose share of all views is an exact count, about `0.1961`. -/
noncomputable section
namespace NunatakCores
open Classical Finset Common Common.KeyOnly
open scoped ENNReal

namespace Local
/-- The residues whose representative lies in `[a, q - a)`. -/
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
/-- The views that keep the margins `16 β` and `8 β`. -/
@[irreducible] def windowed : Finset View :=
  univ ×ˢ (Fintype.piFinset fun _ => inner 3136) ×ˢ (Fintype.piFinset fun _ => inner 1568)
theorem mem_windowed {p : Profile} {v : View} (h : p.Test v) : v ∈ windowed := by
  unfold windowed
  simp only [mem_product, mem_univ, Fintype.mem_piFinset, inner, mem_filter, true_and]
  exact ⟨fun i => by have := h.1 i; omega, fun i => by have := h.2 i; omega⟩
theorem card_windowed : windowed.card = 16 ^ 1536 * ((q - 6272) ^ 1536 * (q - 3136) ^ 1280) := by
  unfold windowed
  simp only [card_product, card_univ, Fintype.card_piFinset, prod_const, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  rw [card_inner _ (by norm_num), card_inner _ (by norm_num)]
theorem card_view : Fintype.card View = 16 ^ 1536 * (q ^ 1536 * q ^ 1280) := by
  simp only [View, High, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem count_lt : windowed.card * 5 < Fintype.card View := by
  rw [card_windowed, card_view]
  set_option exponentiation.threshold 4096 in decide
end Local
open Local

theorem rare : Rare := fun p => by
  have sub : {v | p.Test v} ⊆ (windowed : Set View) := fun v h => Finset.mem_coe.2 (mem_windowed h)
  calc (unif View).toOuterMeasure {v | p.Test v} ≤ (unif View).toOuterMeasure (windowed : Set View) :=
        MeasureTheory.OuterMeasure.mono _ sub
    _ = (windowed.card : ℝ≥0∞) / Fintype.card View := by
        rw [PMF.toOuterMeasure_uniformOfFintype_apply]
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
    _ < 1 / 5 := by
        have h0 : (Fintype.card View : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        rw [ENNReal.div_lt_iff (.inl h0) (.inl (ENNReal.natCast_ne_top _)), mul_comm, ← mul_div_assoc, mul_one,
          ENNReal.lt_div_iff_mul_lt (.inl (by norm_num)) (.inl (by norm_num))]
        exact_mod_cast count_lt
end NunatakCores
