import ExactSeeds.SlotBatch.Proof.ValuesBase
/-! # Positions of lines that keep each group of 25 rows in one of nine slots

Lines come in blocks of `J`, and block `i` belongs to slot `i % 9`. The lines of a slot are counted in order and fill groups of 25 rows, and group
`g` belongs to slot `g % 9`. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness
open Classical Finset

/-- The slot of a number. -/
def slot (n : ℕ) : Fin 9 := ⟨n % 9, Nat.mod_lt _ (by decide)⟩
theorem slot_eq {n : ℕ} {s : Fin 9} : slot n = s ↔ n % 9 = s.val := Fin.ext_iff
/-- The index of line `l` among the lines of its slot. -/
def index (J l : ℕ) : ℕ := l / J / 9 * J + l % J
/-- The position of a line among the rows. -/
def spot (J : ℕ) [NeZero J] : Equiv.Perm ℕ :=
  let swap {α β γ : Type} : (α × β) × γ ≃ (α × γ) × β := (Equiv.prodAssoc ..).trans
    (((Equiv.refl α).prodCongr (Equiv.prodComm β γ)).trans (Equiv.prodAssoc ..).symm)
  (Nat.divModEquiv J).trans <| ((Nat.divModEquiv 9).prodCongr (.refl _)).trans <| swap.trans <|
    (((Nat.divModEquiv J).symm.trans (Nat.divModEquiv 25)).prodCongr (.refl _)).trans <| swap.trans <|
      ((Nat.divModEquiv 9).symm.prodCongr (.refl _)).trans (Nat.divModEquiv 25).symm
variable {J : ℕ} [NeZero J]
theorem spot_eq (l : ℕ) : spot J l = (index J l / 25 * 9 + l / J % 9) * 25 + index J l % 25 := rfl
theorem spot_div (l : ℕ) : spot J l / 25 = index J l / 25 * 9 + l / J % 9 := by rw [spot_eq]; omega
/-- A group keeps to the slot of the blocks of its lines. -/
theorem slot_spot (l : ℕ) : slot (spot J l / 25) = slot (l / J) := Fin.ext (by simp only [slot, spot_div]; omega)
theorem index_lt {l c : ℕ} (h : l < J * (9 * c)) : index J l < J * c := by
  have a : l / J < 9 * c := Nat.div_lt_of_lt_mul h
  have b : (l / J / 9 + 1) * J ≤ c * J := Nat.mul_le_mul_right _ (by omega)
  have d := Nat.mod_lt l (NeZero.pos J)
  rw [index, mul_comm J c]
  rw [Nat.succ_mul] at b
  omega
theorem spot_lt {l c T : ℕ} (h : l < J * (9 * c)) (hT : J * c ≤ 25 * T) : spot J l < 225 * T := by
  have := index_lt h
  rw [spot_eq]
  omega
/-- The groups of a slot, for `9 c` blocks. -/
theorem groups_le {b c T : ℕ} (hb : b ≤ J * (9 * c)) (hT : J * c ≤ 25 * T) (s : Fin 9) :
    #(({l ∈ range b | slot (spot J l / 25) = s}).image fun l => spot J l / 25) ≤ T := by
  refine (card_le_card (t := (range T).image fun t => t * 9 + s.val) fun g hg => ?_).trans (card_image_le.trans (card_range T).le)
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hg
  obtain ⟨lt, e⟩ := mem_filter.1 hl
  have := index_lt ((mem_range.1 lt).trans_le hb)
  rw [slot_spot, slot_eq] at e
  exact mem_image.2 ⟨index J l / 25, mem_range.2 (by omega), by rw [spot_div, e]⟩
/-- Among `9 c` numbers, `c` lie in each slot. -/
theorem card_slot (c : ℕ) (s : Fin 9) : #{l ∈ range (9 * c) | slot l = s} = c := by
  have : {l ∈ range (9 * c) | slot l = s} = (range c).image fun t => t * 9 + s.val := Finset.ext fun l => by
    have := s.2
    simp only [mem_filter, mem_range, mem_image, slot_eq]
    exact ⟨fun h => ⟨l / 9, by omega, by omega⟩, fun ⟨t, a, b⟩ => by omega⟩
  rw [this, card_image_of_injective _ fun a b (h : a * 9 + _ = b * 9 + _) => by omega, card_range]
/-- Among `81 c` numbers, `c` or more lie in each pair of slots. -/
theorem card_pair (c : ℕ) (s s' : Fin 9) : c ≤ #{l ∈ range (81 * c) | slot l = s ∧ slot (l / 9) = s'} := by
  have := s.2
  have := s'.2
  refine (card_range c).ge.trans (card_le_card_of_injOn (fun t => 81 * t + 9 * s'.val + s.val) (fun t ht => ?_) fun a _ b _ h => ?_)
  · have := mem_range.1 ht
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, slot_eq]
    omega
  · simp only at h; omega
theorem length_filter_product {α β : Type} (l : List α) (l' : List β) (p : α → Bool) :
    ((l ×ˢ l').filter fun x => p x.1).length = (l.filter p).length * l'.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.product_cons, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_map, List.length_map]
    cases h : p a <;> simp [Function.comp_def, h, Nat.succ_mul, add_comm]
end ExactSeeds.SlotBatch.Witness
