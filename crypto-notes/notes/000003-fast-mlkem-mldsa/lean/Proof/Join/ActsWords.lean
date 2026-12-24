import Proof.Join.Defs
import Proof.Top.CheckSound
import Isa.AbiLemmas
/-! # Strings in registers and memory, as words and as bytes -/
namespace PQ.Join
open Isa Isa.Core Isa.X86
open Top hiding Place
open NistP.Edge (Ptr Cell encode)
open Spec.Keccak (little)

/-- An input or result: a register with its value in C, or a span at a base with its pointer in C. -/
inductive Item where
  | reg (l : Loc) (v : NistP.Edge.Val)
  | span (b : Nat) (q : Ptr) (s : Span)

namespace Item
def places : Item → List Place
  | reg l _ => [.reg l]
  | span b _ s => s.cells b
def size : Item → Nat
  | reg .. => 8
  | span _ _ s => s.2 - s.1
def cells (m : NistP.Edge.Mem) : Item → List Cell
  | reg _ v => (encode 8 v).getD []
  | span _ q s => spanCells m q s
def bytes (β : Nat → W) (st : State) : Item → Bytes
  | reg l _ => word (st.reg l).toNat
  | span b _ s => (List.range (s.2 - s.1)).map fun k => st.mem (addr β b (s.1 + k))
def Good (rs : List Region) : Item → Prop
  | reg .. => True
  | span b _ s => s.1 % 8 = 0 ∧ s.1 ≤ s.2 ∧ (∀ o, s.1 ≤ o → o < s.2 → ∃ r ∈ rs, r.Has b o) ∧ (s.2 % 8 = 0 ∨ ∀ r ∈ rs, ∀ o, r.Has b o → o < s.2)
end Item

def At (β : Nat → W) (rs : List Region) (st : State) : Place → W → Prop
  | .reg l, w => w = st.reg l
  | .cell b k, w => CellIs β rs st.mem b k w

variable {β : Nat → W} {rs : List Region} {st : State}

theorem length_bytes (t : Item) : (t.bytes β st).length = t.size := by cases t <;> simp [Item.bytes, Item.size, word]

theorem length_places {t : Item} (h : t.Good rs) : t.places.length = (t.size + 7) / 8 := by
  cases t with
  | reg => simp [Item.places, Item.size]
  | span b q s => have := h.1; have := h.2.1; simp only [Item.places, Item.size, Span.cells, List.length_map, List.length_range']; omega

theorem places_span {b q s k} (h : k < (Item.span b q s).places.length) : (Item.span b q s).places[k]? = some (.cell b (s.1 / 8 + k)) := by
  simp only [Item.places, Span.cells, List.length_map, List.length_range'] at h ⊢
  simp [h]

theorem bytes_of_at {t : Item} (h : t.Good rs) {y : List W} (a : ∀ k pl, t.places[k]? = some pl → At β rs st pl (y.getD k 0)) :
    bytesOf y t.size = t.bytes β st := by
  cases t with
  | reg l v =>
    have : y.getD 0 0 = st.reg l := a 0 _ rfl
    unfold bytesOf Item.bytes word
    refine List.map_congr_left fun i hi => ?_
    have : i < 8 := List.mem_range.1 hi
    rw [byteOf, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, ‹y.getD 0 0 = _›]
  | span b q s =>
    refine List.map_congr_left fun i hi => ?_
    have lt : i < s.2 - s.1 := List.mem_range.1 hi
    have l := length_places h
    obtain ⟨h1, h2, h3, -⟩ := h
    obtain ⟨r, hr, has⟩ := h3 (s.1 + i) (by omega) (by omega)
    have e : 8 * (s.1 / 8 + i / 8) + i % 8 = s.1 + i := by omega
    have := a (i / 8) _ (places_span (by rw [l]; simp only [Item.size]; omega)) r hr (i % 8) (by omega) (e ▸ has)
    rw [Abi.byteOf_cell, ← this, e]

theorem cut_of_at : ∀ {L : List Item} {y : List W}, (∀ t ∈ L, t.Good rs) →
    (∀ k pl, (L.flatMap Item.places)[k]? = some pl → At β rs st pl (y.getD k 0)) → cut (L.map Item.size) y = L.map (Item.bytes β st)
  | [], _, _, _ => rfl
  | t :: L, y, g, a => by
    have l := length_places (g t (by simp))
    rw [List.map_cons, cut, List.map_cons, bytes_of_at (g t (by simp)) fun k pl e => a k pl ?_, cut_of_at (fun t h => g t (by simp [h])) fun k pl e => ?_]
    · have := a (t.places.length + k) pl (by rw [List.flatMap_cons, List.getElem?_append_right (by omega)]; simpa using e)
      simpa [l] using this
    · rw [List.flatMap_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem at_packed : ∀ {L : List Item} {r : List W}, (∀ t ∈ L, t.Good rs) →
    ∀ k pl, (L.flatMap Item.places)[k]? = some pl → At β rs st pl ((packed (L.map (Item.bytes β st)) ++ r).getD k 0)
  | [], _, _, _, _, e => nomatch e
  | t :: L, r, g, k, pl, e => by
    have l := length_places (g t (by simp))
    rw [List.map_cons, packed, List.append_assoc, List.getD_eq_getElem?_getD, length_bytes, ← l]
    rw [List.flatMap_cons] at e
    by_cases lt : k < t.places.length
    · rw [List.getElem?_append_left lt] at e
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, List.getElem?_range lt]
      cases t with
      | reg x v =>
        obtain rfl : k = 0 := by simpa [Item.places] using lt
        cases e
        have : (word (st.reg x).toNat).take 8 = word (st.reg x).toNat := List.take_of_length_le (by simp [word])
        simp [At, Item.bytes, this, little_of_word (st.reg x).isLt]
      | span b q s =>
        obtain rfl := Option.some.inj (e.symm.trans (places_span lt))
        obtain ⟨h1, h2, -, h4⟩ := g _ (List.mem_cons_self ..)
        intro r hr j hj has
        simp only [Item.size] at l
        have lt' : 8 * k + j < s.2 - s.1 := by
          rcases h4 with h4 | h4
          · omega
          · have := h4 r hr _ has; omega
        have : little (((Item.bytes β st (.span b q s)).drop (8 * k)).take 8) < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (little_lt _) (Nat.pow_le_pow_right (n := 256) (j := 8) (by decide) (by simp; omega))
        simp only [byteOf, Option.map_some, Option.getD_some, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt this, little_byte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero]
        rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
        simp only [Item.bytes, List.getElem?_map, List.getElem?_range lt', Option.map_some, Option.getD_some]
        congr 2; omega
    · rw [List.getElem?_append_right (by omega)] at e
      rw [List.getElem?_append_right (by simpa using lt), ← List.getD_eq_getElem?_getD]
      simpa using at_packed (fun t h => g t (by simp [h])) _ pl e

theorem size_packed : ∀ {L : List Item}, (∀ t ∈ L, t.Good rs) → (packed (L.map (Item.bytes β st))).length = (L.flatMap Item.places).length
  | [], _ => rfl
  | t :: L, g => by
    simp [packed, length_bytes, length_places (g t (by simp)), size_packed fun t h => g t (List.mem_cons_of_mem _ h)]

theorem public_packed : ∀ {L : List (Item × Bool)} {a r : List W}, (∀ t ∈ L, t.1.Good rs) →
    ((((L.flatMap fun t => t.1.places.map (·, t.2)).zipIdx a.length).filter (·.1.2)).map (·.2)).map
      ((a ++ packed (L.map (·.1.bytes β st)) ++ r).getD · 0) = packed ((L.filter (·.2)).map (·.1.bytes β st))
  | [], _, _, _ => rfl
  | (t, b) :: L, a, r, g => by
    have l : t.places.length = (t.size + 7) / 8 := length_places (g _ (List.mem_cons_self ..))
    have all : ∀ l : List (Place × Nat), l.filter (fun _ => true) = l := fun _ => List.filter_eq_self.2 fun _ _ => rfl
    have ih := public_packed (L := L) (r := r) (a := a ++ packed [t.bytes β st]) fun t h => g t (List.mem_cons_of_mem _ h)
    have e : (a ++ packed [t.bytes β st]).length = a.length + t.places.length := by simp [packed, length_bytes, l]
    rw [e] at ih
    simp only [packed, List.append_nil, List.append_assoc] at ih
    simp only [List.flatMap_cons, List.zipIdx_append, List.filter_append, List.map_append, List.map_cons, packed, List.length_map,
      List.append_assoc, ih]
    cases b
    · simp [List.zipIdx_map, List.filter_map, Function.comp_def]
    · simp only [List.filter_cons_of_pos, List.map_cons, packed]
      congr 1
      refine List.ext_getElem (by simp [List.zipIdx_map, List.filter_map, Function.comp_def, l, all, length_bytes]) fun i h1 h2 => ?_
      simp [List.zipIdx_map, List.filter_map, Function.comp_def, all, List.getElem?_append_right, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]

end PQ.Join
