import MoulinMajority.Live.Hints.Plan
/-! # The places of a uniform vector -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games
open scoped ENNReal

/-- The rounding of w to 14 bits, before the reduction. -/
def cell (w : ℕ) : ℕ := (2 ^ 15 * w + 8380417) / (2 * 8380417)
/-- The least value in cell j or above. -/
def floorOf (j : ℕ) : ℕ := min 8380417 ((2 * 8380417 * j - 8380417 + 32767) / 32768)
theorem le_cell {w j : ℕ} (hw : w < 8380417) : j ≤ cell w ↔ floorOf j ≤ w := by
  unfold cell floorOf
  rw [Nat.le_div_iff_mul_le (by decide)]
  omega
theorem cell_le {w : ℕ} (hw : w < 8380417) : cell w ≤ 16384 := by unfold cell; omega
theorem floorOf_le (j : ℕ) : floorOf j ≤ 8380417 := min_le_left ..
def sizes (r : ℕ) : ℕ := ∑ m ∈ range 17, (floorOf (1024 * m + (r + 512) % 1024 + 1) - floorOf (1024 * m + (r + 512) % 1024))
theorem sizes_eq : ∀ r < 1024, sizes r = 8184 + if r = 512 then 1 else 0 := by decide +kernel
theorem card_cells {r : ℕ} (hr : r < 1024) : #{w ∈ range 8380417 | (cell w + 512) % 1024 = r} = sizes r := by
  rw [card_eq_sum_card_fiberwise (f := fun w => cell w / 1024) (t := range 17) fun w hw => by
    have := cell_le (mem_range.1 (mem_filter.1 (mem_coe.1 hw)).1)
    exact mem_coe.2 (mem_range.2 (show cell w / 1024 < 17 by omega))]
  refine sum_congr rfl fun m _ => ?_
  rw [← Nat.card_Ico]
  refine congrArg card (Finset.ext fun w => ?_)
  simp only [mem_filter, mem_range, mem_Ico]
  have top := floorOf_le (1024 * m + (r + 512) % 1024 + 1)
  constructor
  · rintro ⟨⟨hw, a⟩, b⟩
    refine ⟨(le_cell hw).1 (by omega), not_le.1 fun h => ?_⟩
    have := (le_cell hw).2 h
    omega
  · rintro ⟨a, b⟩
    have hw : w < 8380417 := by omega
    have h1 := (le_cell hw).2 a
    have h2 : ¬ 1024 * m + (r + 512) % 1024 + 1 ≤ cell w := fun h => absurd ((le_cell hw).1 h) (not_le.2 b)
    omega
/-- The place of one value. -/
def placeOf (w : Fq) : ZMod 1024 := res ((2 ^ (14 + 1) * w.val + q) / (2 * q) : ℕ)
theorem placeOf_eq (w : Fq) (r : ZMod 1024) : placeOf w = r ↔ (cell w.val + 512) % 1024 = r.val := by
  have e : placeOf w = ((cell w.val + 512 : ℕ) : ZMod 1024) := by
    unfold placeOf res
    rw [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    change (cell w.val % 2 ^ 14 + 512) % 1024 = _
    omega
  rw [e, ← ZMod.val_natCast (n := 1024)]
  exact ⟨congrArg _, fun h => ZMod.val_injective _ h⟩
theorem card_place (W : Fq) (r : ZMod 1024) : #{w : Fq | placeOf (w + W) = r} = 8184 + if r = 512 then 1 else 0 := by
  have shift : #{w : Fq | placeOf (w + W) = r} = #{w : Fq | placeOf w = r} :=
    card_equiv (Equiv.addRight W) fun w => by simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
  have vals : #{w : Fq | placeOf w = r} = #{w ∈ range 8380417 | (cell w + 512) % 1024 = r.val} :=
    card_nbij' (fun w => w.val) (fun w => (w : Fq))
      (fun w hw => mem_coe.2 (mem_filter.2 ⟨mem_range.2 (ZMod.val_lt w), (placeOf_eq w r).1 (mem_filter.1 (mem_coe.1 hw)).2⟩))
      (fun w hw => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (placeOf_eq _ r).2 (by
        obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hw)
        rw [ZMod.val_natCast_of_lt (show w < q from mem_range.1 a)]; exact b)⟩))
      (fun w _ => ZMod.natCast_zmod_val w)
      fun w hw => ZMod.val_natCast_of_lt (show w < q from mem_range.1 (mem_filter.1 (mem_coe.1 hw)).1)
  rw [shift, vals, card_cells (ZMod.val_lt r), sizes_eq _ (ZMod.val_lt r)]
  refine congrArg _ (if_congr ⟨fun h => ZMod.val_injective _ (h.trans (by decide)), fun h => by rw [h]; decide⟩ rfl rfl)
theorem mean_coords {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β] {n : ℕ} (f : Fin n → α → β)
    (Φ : (Fin n → β) → ℝ≥0∞) : mean (unif (Fin n → α)) (fun w => Φ fun i => f i (w i)) =
      ∑ r : Fin n → β, (∏ i, (#{x | f i x = r i} / Fintype.card α : ℝ≥0∞)) * Φ r := by
  have c0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mean, tsum_fintype, ← sum_fiberwise univ fun (w : Fin n → α) i => f i (w i)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun w hw => show unif (Fin n → α) w * (Φ fun i => f i (w i)) = (Fintype.card α : ℝ≥0∞)⁻¹ ^ n * Φ r by
    rw [(mem_filter.1 hw).2, unif_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow], sum_const, nsmul_eq_mul,
    ← mul_assoc]
  refine congrArg (· * Φ r) ?_
  have e : ({w | (fun i => f i (w i)) = r} : Finset (Fin n → α)) = Fintype.piFinset fun i => ({x | f i x = r i} : Finset α) := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  simp only [div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
theorem spread : Spread := fun W => ⟨fun _ => 512, fun Φ => by
  refine (mean_coords (fun i w => placeOf (w + W i)) Φ).trans (sum_congr rfl fun r _ => congrArg (· * Φ r) (prod_congr rfl fun i _ => ?_))
  rw [card_place, ZMod.card]⟩
end MoulinMajority.Live.Hints
