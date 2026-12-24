import ExactSeeds.SlotRuns.Witness.Engine
/-! # Test slots that are spread, and keys for covers by groups

If no slot holds more than a quarter of the test slots of a part, check 1 needs one level less. If the holders fall into groups, the sets
of `κ` holders inside a group serve as anchors, and fewer keys for covers are needed. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine

/-! ## Layouts -/

section Layouts
variable {S : Type} {σ : Slots} {κ : ℕ}
/-- The test slots of the part `P` that `s` puts in the slot `t`. -/
def seated (σ : Slots) (s : PerSlot S) (t : S) (P : Part) : Finset (Fin (σ.count P)) := {j | s P j = t}
theorem mem_seated {s : PerSlot S} {t P} {j : Fin (σ.count P)} : j ∈ seated σ s t P ↔ s P j = t := by simp [seated]
/-- No slot holds more than a quarter, rounded up, of the test slots of a part, for their vectors modulo `p` and for those of bits. -/
def Spread (σ : Slots) (L : Layout S) : Prop :=
  ∀ t P, 4 * #(seated σ L.short t P) ≤ σ.count P + 3 ∧ 4 * #(seated σ L.table t P) ≤ σ.count P + 3
/-- Test slots that take four or more slots in turns, from any start, put at most a quarter in each. -/
theorem seated_turns (four : 4 ≤ κ) (s : PerSlot (Fin κ)) (r : Part → ℕ) (h : ∀ P j, (s P j).val = (j + r P) % κ) (t P) :
    4 * #(seated σ s t P) ≤ σ.count P + 3 := by
  have : #(seated σ s t P) ≤ #(range ((σ.count P + 3) / 4)) := card_le_card_of_injOn (fun j => j.val / κ)
    (fun j _ => by
      have := Nat.div_le_div_left (a := j.val) four (by decide)
      have := j.2
      simp only [coe_range, Set.mem_Iio]; omega)
    fun j hj j' hj' e => by
      have a : (j.val + r P) % κ = (j'.val + r P) % κ := by
        rw [← h, ← h, mem_seated.1 hj, mem_seated.1 hj']
      have b : j.val % κ = j'.val % κ := Nat.ModEq.add_right_cancel' _ a
      exact Fin.ext (by rw [← Nat.div_add_mod j.val κ, ← Nat.div_add_mod j'.val κ, b, show j.val / κ = j'.val / κ from e])
  rw [card_range] at this
  omega
/-- **Turns are spread.** A layout whose test slots take four or more slots in turns is spread, from any starts. -/
theorem spread_of_turns (four : 4 ≤ κ) (L : Layout (Fin κ)) (r r' : Part → ℕ) (h : ∀ P j, (L.short P j).val = (j + r P) % κ)
    (h' : ∀ P j, (L.table P j).val = (j + r' P) % κ) : Spread σ L :=
  fun t P => ⟨seated_turns four _ r h t P, seated_turns four _ r' h' t P⟩
/-- The layout in which all places and test slots take the slots in turns. -/
def turns (one : 0 < κ) : Layout (Fin κ) :=
  let s (j : ℕ) : Fin κ := ⟨j % κ, Nat.mod_lt _ one⟩
  ⟨fun k _ => s k, fun _ => s, fun _ => s, fun _ => s, fun _ => s, fun i => s i, fun k => s k, fun i => s i⟩
/-- On at most 26 slots it puts products of both rings into each slot, so each slot has an `x₀` and a place of Open. -/
theorem turns_busy (one : 0 < κ) (few : κ ≤ 26) (t : Fin κ) : ∀ c, c ≠ .long → (turns one).Busy design c t
  | .two, _ => ⟨(⟨.low, t, t.2.trans_le few⟩, 0), Fin.ext (Nat.mod_eq_of_lt t.2)⟩
  | .short, _ => ⟨.inl ⟨.low, 0, by decide⟩, ⟨t, t.2.trans_le few⟩, Fin.ext (Nat.mod_eq_of_lt t.2)⟩
  | .long, h => absurd rfl h
/-- The entries of a slot on bits: three products for each Mark, and `x₀`. -/
theorem entries_two (L : Layout S) (t : S) : #(entries σ L .two t) ≤ (∑ P, #(seated σ L.table t P)) * 3 + 1 := by
  have : entries σ L .two t ⊆ insertNone ((univ.sigma (seated σ L.table t)) ×ˢ univ) := by
    rintro (_ | ⟨x, i⟩) h
    · simp
    · simpa [seated] using show L.table x.1 x.2 = t from mem_entries.1 h
  simpa using card_le_card this
/-- The entries of a slot modulo `p`: at most 128 products of Fetch, the products of Shift, and `x₀`. -/
theorem entries_short (L : Layout S) (t : S) : #(entries σ L .short t) ≤ 128 + (∑ P, #(seated σ L.short t P) * P.height) + 1 := by
  have : entries σ L .short t ⊆ insertNone (univ.disjSum ((univ.sigma (seated σ L.short t)).sigma fun _ => univ)) := by
    rintro (_ | x | ⟨x, i⟩) h
    · simp
    · simp
    · simpa [seated] using show L.short x.1 x.2 = t from mem_entries.1 h
  have e : ∑ P : Part, P.width = 128 := Shares.Witness.sum_part _
  simpa [sum_sigma, e] using card_le_card this
/-- **Few products in a slot.** At the design's test slots, a slot of a spread layout has at most 48 products on bits and 480 modulo `p`,
beside `x₀`. -/
theorem entries_spread {L : Layout S} (h : Spread design L) (t : S) : #(entries design L .two t) ≤ 49 ∧ #(entries design L .short t) ≤ 481 := by
  have a := entries_two (σ := design) L t
  have b := entries_short (σ := design) L t
  have low : _ ≤ 29 ∧ _ ≤ 29 := h t .low
  have kept : _ ≤ 20 ∧ _ ≤ 20 := h t .kept
  have fresh : _ ≤ 18 ∧ _ ≤ 18 := h t .fresh
  rw [Shares.Witness.sum_part] at a b
  simp only [Part.height] at b
  omega
/-- Two levels on bits and three modulo `p`. -/
def fewer : Rg → List ℕ | .two => [7, 7] | .short => [8, 8, 8] | .long => []
theorem entries_fewer {L : Layout S} (h : Spread design L) (t : S) : ∀ c, c ≠ .long → #(entries design L c t) ≤ (fewer c).prod
  | .two, _ => (entries_spread h t).1
  | .short, _ => (entries_spread h t).2.trans (by decide)
  | .long, h => absurd rfl h
end Layouts

/-! ## Keys by groups -/

section Groups
variable {N g κ : ℕ}
/-- Holder `j` is in group `j` modulo `g`. An anchor is a set of `κ` holders in one group, and it shares a key with each other holder. -/
def groups (N g κ : ℕ) : Finset (Finset (Fin N)) := {B | ∃ O, #O = κ ∧ (∃ i, ∀ j ∈ O, j.val % g = i) ∧ ∃ j ∉ O, B = insert j O}
theorem groups_card : ∀ B ∈ groups N g κ, #B = κ + 1 := fun B h => by
  obtain ⟨O, c, -, j, n, rfl⟩ := (mem_filter.1 h).2
  rw [card_insert_of_notMem n, c]
/-- More than `g (κ - 1)` holders have `κ` members in one group. -/
theorem groups_anchor (pos : 0 < g) (A : Finset (Fin N)) (h : g * (κ - 1) < #A) : ∃ O ⊆ A, #O = κ ∧ ∀ j ∉ O, insert j O ∈ groups N g κ := by
  obtain ⟨i, -, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := A) (t := range g) (f := fun j => j.val % g) (n := κ - 1)
    (fun j _ => mem_range.2 (Nat.mod_lt _ pos)) (by rwa [card_range])
  obtain ⟨O, s, c⟩ := exists_subset_card_eq (s := {j ∈ A | j.val % g = i}) (n := κ) (by omega)
  exact ⟨O, s.trans (filter_subset ..), c, fun j n =>
    mem_filter.2 ⟨mem_univ _, O, c, ⟨i, fun l hl => (mem_filter.1 (s hl)).2⟩, j, n, rfl⟩⟩
/-- **Keys by groups serve.** Let all `M` preparers be online, `κ ≤ min(M - 2f, f + 1)` and `f + g (κ - 1) < M`. Then the keys of `g` groups meet
what packed places ask for. -/
theorem spare_of_groups {Γ : Profile} (G : Engine Γ) (all : Γ.T = Γ.M) (room : 2 * Γ.f + G.kappa ≤ Γ.M) (few : G.kappa ≤ Γ.f + 1)
    (pos : 0 < g) (many : Γ.f + g * (G.kappa - 1) < Γ.M) (keys : G.family = groups Γ.N g G.kappa) : G.Spare :=
  ⟨all, room, few, keys ▸ groups_card, fun A h => keys ▸ groups_anchor pos A (by omega)⟩
/-- **Two groups among 25.** With all 25 preparers online, eight corrupt and nine slots, the keys of two groups, of 13 and 12 holders, meet what
packed places ask for. Not each set of ten holders has a key. -/
theorem wide_spare {Γ : Profile} (G : Engine Γ) (sizes : Γ.T = 25 ∧ Γ.M = 25 ∧ Γ.f = 8 ∧ G.kappa = 9) (keys : G.family = groups Γ.N 2 9) :
    G.Spare ∧ #{j : Fin 25 | j.val % 2 = 0} = 13 ∧ #{j : Fin 25 | j.val % 2 = 1} = 12 ∧ (Iio 10 : Finset (Fin 25)) ∉ groups 25 2 9 := by
  obtain ⟨a, b, c, d⟩ := sizes
  refine ⟨spare_of_groups G (g := 2) (by omega) (by omega) (by omega) two_pos (by omega) (d ▸ keys), by decide, by decide, fun h => ?_⟩
  obtain ⟨O, c, ⟨i, same⟩, j, -, e⟩ := (mem_filter.1 h).2
  have : #O ≤ #{l ∈ (Iio 10 : Finset (Fin 25)) | l.val % 2 = i} :=
    card_le_card fun l hl => mem_filter.2 ⟨e ▸ mem_insert_of_mem hl, same l hl⟩
  have five : ∀ i < 2, #{l ∈ (Iio 10 : Finset (Fin 25)) | l.val % 2 = i} = 5 := by decide
  obtain ⟨l, hl⟩ := card_pos.1 (show 0 < #O by omega)
  have := five i (same l hl ▸ Nat.mod_lt _ two_pos)
  omega
end Groups
end ExactSeeds.SlotRuns.Witness
