import NistP.Edge.Core
import NistP.Edge.Bytes
set_option linter.deprecated false
/-!
# Memory: reads after writes, allocations and deallocations

Final memories are written out as the base memory with writes and allocations on top.  Writes into an allocated object
are merged into its cells, so that the memory stays of the form `(base.write ..).push b₁ .. .push bₖ`.
-/
namespace NistP.Edge

/-- The bytes of a string. -/
def bytes (l : Bytes) : List Cell := l.map .byte

/-- `n` bytes of `x`, least significant first. -/
def le (n x : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (x >>> (8 * i))

/-- The number with these bytes, least significant first. -/
def unle : Bytes → Nat
  | [] => 0
  | b :: r => b.toNat + 256 * unle r

/-- `c` with `l` in place from `o` on, as far as `c` goes. -/
def overlay (c : List Cell) (o : Nat) (l : List Cell) : List Cell :=
  (List.range c.length).map fun i => if o ≤ i ∧ i - o < l.length then l.getD (i - o) .unset else c.getD i .unset

/-- `n` elements from `o` on. -/
def slice {α : Type} (c : List α) (o n : Nat) : List α := (c.drop o).take n

/-- `c` with `l` in place of its elements from `o` on. -/
def splice {α : Type} (c : List α) (o : Nat) (l : List α) : List α := c.take o ++ l ++ c.drop (o + l.length)

/-- Words, least significant byte first. -/
def words (ws : List UInt64) : Bytes := ws.flatMap fun w => le 8 w.toNat

/-- The cells of a stored pointer. -/
def parts (v : Val) : List Cell := (List.range 8).map (.part v)

namespace Mem

def extent (m : Mem) (b : Nat) : Nat := (m[b]?.map (·.cells.size)).getD 0
def opened (m : Mem) (b : Nat) : Bool := (m[b]?.map (·.writable)).getD false
def aligned (m : Mem) (b o al : Nat) : Bool := (m[b]?.map (·.aligned o al)).getD false

theorem ok_iff (m : Mem) (p : Ptr) (n al : Nat) :
    m.ok p n al = true ↔ p.blk < m.size ∧ p.lo ≤ p.off ∧ p.off + n ≤ p.hi ∧ p.hi ≤ m.extent p.blk ∧ m.aligned p.blk p.off al = true := by
  unfold ok extent aligned
  cases h : m[p.blk]? with
  | none =>
    simp only [Option.any_none, Bool.false_eq_true, false_iff, Option.map_none, Option.getD_none, not_and]
    intro hb; simp [Array.getElem?_eq_getElem hb] at h
  | some b =>
    have hb : p.blk < m.size := by
      rcases Nat.lt_or_ge p.blk m.size with h1 | h1
      · exact h1
      · simp [Array.getElem?_eq_none h1] at h
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, Option.map_some, Option.getD_some, hb, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem room_iff (m : Mem) (p : Ptr) (n al : Nat) : m.room p n al = true ↔ m.ok p n al = true ∧ m.opened p.blk = true := by
  unfold room opened
  cases h : m[p.blk]? with
  | none => simp [ok, h]
  | some b => simp

@[simp] theorem size_write (m : Mem) (p : Ptr) (l : List Cell) : (m.write p l).size = m.size := by simp [write]
@[simp] theorem size_push (m : Mem) (b : Block) : (m.push b).size = m.size + 1 := by simp

private theorem foldl_set_size (l : List (Cell × Nat)) (o : Nat) (c : Array Cell) :
    (l.foldl (fun c x => c.setIfInBounds (o + x.2) x.1) c).size = c.size := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => simp [List.foldl_cons, ih]

theorem getElem?_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) :
    (m.write p l)[b]? = m[b]?.map fun x => if b = p.blk then
      { x with cells := l.zipIdx.foldl (fun c y => c.setIfInBounds (p.off + y.2) y.1) x.cells } else x := by
  unfold write
  rw [Array.getElem?_modify]
  by_cases h : p.blk = b
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp] theorem extent_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) : (m.write p l).extent b = m.extent b := by
  unfold extent; rw [getElem?_write]
  cases m[b]? with
  | none => rfl
  | some x => by_cases h : b = p.blk <;> simp [h, foldl_set_size]

@[simp] theorem opened_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) : (m.write p l).opened b = m.opened b := by
  unfold opened; rw [getElem?_write]
  cases m[b]? with
  | none => rfl
  | some x => by_cases h : b = p.blk <;> simp [h]

@[simp] theorem aligned_write (m : Mem) (p : Ptr) (l : List Cell) (b o al : Nat) :
    (m.write p l).aligned b o al = m.aligned b o al := by
  unfold aligned; rw [getElem?_write]
  cases m[b]? with
  | none => rfl
  | some x => by_cases h : b = p.blk <;> simp [h, Block.aligned]

theorem extent_push (m : Mem) (x : Block) (b : Nat) :
    Mem.extent (m.push x) b = if b = m.size then x.cells.size else m.extent b := by
  unfold extent; rw [Array.getElem?_push]; split <;> simp_all

theorem opened_push (m : Mem) (x : Block) (b : Nat) :
    Mem.opened (m.push x) b = if b = m.size then x.writable else m.opened b := by
  unfold opened; rw [Array.getElem?_push]; split <;> simp_all

theorem aligned_push (m : Mem) (x : Block) (b o al : Nat) :
    Mem.aligned (m.push x) b o al = if b = m.size then x.aligned o al else m.aligned b o al := by
  unfold aligned; rw [Array.getElem?_push]; split <;> simp_all


theorem foldl_set_get (o : Nat) : ∀ (l : List Cell) (k : Nat) (c : Array Cell) (i : Nat),
    ((l.zipIdx k).foldl (fun c y => c.setIfInBounds (o + y.2) y.1) c)[i]? =
      if o + k ≤ i ∧ i - (o + k) < l.length ∧ i < c.size then l[i - (o + k)]? else c[i]?
  | [], k, c, i => by simp
  | x :: l, k, c, i => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [foldl_set_get o l (k + 1) _ i]
    simp only [Array.size_setIfInBounds, Array.getElem?_setIfInBounds, List.length_cons]
    by_cases h1 : o + (k + 1) ≤ i ∧ i - (o + (k + 1)) < l.length ∧ i < c.size
    · rw [if_pos h1, if_pos ⟨by omega, by omega, h1.2.2⟩]
      rw [show i - (o + k) = (i - (o + (k + 1))) + 1 by omega, List.getElem?_cons_succ]
    · rw [if_neg h1]
      by_cases h2 : o + k = i
      · subst h2; by_cases h3 : o + k < c.size <;> simp [h3]
      · rw [if_neg h2]
        by_cases h3 : o + k ≤ i ∧ i - (o + k) < l.length + 1 ∧ i < c.size
        · exfalso; apply h1; refine ⟨by omega, by omega, h3.2.2⟩
        · rw [if_neg h3]

theorem cell_write (m : Mem) (p : Ptr) (l : List Cell) (b o : Nat) :
    (m.write p l).cell b o =
      if b = p.blk ∧ p.off ≤ o ∧ o - p.off < l.length ∧ o < m.extent b then l.getD (o - p.off) .unset else m.cell b o := by
  unfold cell extent
  rw [getElem?_write]
  cases hb : m[b]? with
  | none => simp
  | some x =>
    by_cases h : b = p.blk
    · simp only [h, ite_true, Option.map_some, Option.bind_some, Option.getD_some, true_and]
      have := foldl_set_get p.off l 0 x.cells o
      simp only [Nat.add_zero] at this
      rw [this]
      by_cases h2 : p.off ≤ o ∧ o - p.off < l.length ∧ o < x.cells.size
      · rw [if_pos h2, if_pos h2, List.getD_eq_getElem?_getD]
      · rw [if_neg h2, if_neg h2]
    · simp [h]

theorem cell_push (m : Mem) (x : Block) (b o : Nat) :
    Mem.cell (m.push x) b o = if b = m.size then x.cells[o]?.getD .unset else m.cell b o := by
  unfold cell; rw [Array.getElem?_push]; split <;> simp_all

theorem read_eq (m : Mem) (p : Ptr) (n : Nat) : m.read p n = (List.range n).map fun i => m.cell p.blk (p.off + i) := rfl

theorem read_write_apart (m : Mem) (p q : Ptr) (l : List Cell) (n : Nat)
    (h : q.blk ≠ p.blk ∨ q.off + n ≤ p.off ∨ p.off + l.length ≤ q.off) : (m.write p l).read q n = m.read q n := by
  simp only [read_eq, cell_write]
  refine List.map_congr_left fun i hi => ?_
  rw [if_neg]; simp at hi; omega

theorem read_write_in (m : Mem) (p q : Ptr) (l : List Cell) (n : Nat) (h1 : q.blk = p.blk) (h2 : p.off ≤ q.off)
    (h3 : q.off + n ≤ p.off + l.length) (h4 : p.off + l.length ≤ m.extent p.blk) :
    (m.write p l).read q n = (l.drop (q.off - p.off)).take n := by
  simp only [read_eq, cell_write]
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  have hn : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [if_pos ⟨h1, by omega, by omega, by rw [h1]; omega⟩, show q.off + i - p.off = q.off - p.off + i by omega]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q.off - p.off + i < l.length by omega)]

theorem read_push_ne (m : Mem) (x : Block) (q : Ptr) (n : Nat) (h : q.blk ≠ m.size) :
    Mem.read (m.push x) q n = m.read q n := by
  simp only [read_eq, cell_push, h, ite_false]

theorem read_push_eq (m : Mem) (c : List Cell) (w : Bool) (al : Nat) (ad : Option Nat) (q : Ptr) (n : Nat)
    (h : q.blk = m.size) (h2 : q.off + n ≤ c.length) :
    Mem.read (m.push ⟨c.toArray, w, al, ad, 0⟩) q n = (c.drop q.off).take n := by
  simp only [read_eq, cell_push, h, ite_true]
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp at hi
  simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (show q.off + i < c.length by omega)]


theorem getElem?_overlay (c : List Cell) (o : Nat) (l : List Cell) (i : Nat) :
    (overlay c o l)[i]? = if i < c.length then some (if o ≤ i ∧ i - o < l.length then l.getD (i - o) .unset else c.getD i .unset)
      else none := by
  unfold overlay
  by_cases h : i < c.length
  · simp [h]
  · simp [h, List.getElem?_eq_none (show (List.range c.length).length ≤ i by simpa using h)]

@[simp] theorem length_overlay (c : List Cell) (o : Nat) (l : List Cell) : (overlay c o l).length = c.length := by simp [overlay]

private theorem cells_write (x : Block) (o : Nat) (l : List Cell) :
    l.zipIdx.foldl (fun c y => c.setIfInBounds (o + y.2) y.1) x.cells = (overlay x.cells.toList o l).toArray := by
  apply Array.ext_getElem?
  intro i
  have := foldl_set_get o l 0 x.cells i
  simp only [Nat.add_zero] at this
  have e2 : (overlay x.cells.toList o l).toArray[i]? = (overlay x.cells.toList o l)[i]? := List.getElem?_toArray
  have e3 : x.cells.toList.length = x.cells.size := Array.length_toList
  rw [this, e2, getElem?_overlay, e3]
  by_cases h : i < x.cells.size
  · by_cases h2 : o ≤ i ∧ i - o < l.length
    · rw [if_pos ⟨h2.1, h2.2, h⟩, if_pos h, if_pos h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2.2]; rfl
    · have : ¬ (o ≤ i ∧ i - o < l.length ∧ i < x.cells.size) := fun h3 => h2 ⟨h3.1, h3.2.1⟩
      rw [if_neg this, if_pos h, if_neg h2, List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_eq_getElem h]; rfl
  · have : ¬ (o ≤ i ∧ i - o < l.length ∧ i < x.cells.size) := fun h3 => h h3.2.2
    rw [if_neg this, if_neg h, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem write_push_ne (m : Mem) (x : Block) (p : Ptr) (l : List Cell) (h : p.blk ≠ m.size) :
    Mem.write (m.push x) p l = (m.write p l).push x := by
  apply Array.ext_getElem?; intro i
  simp only [write, Array.getElem?_modify, Array.getElem?_push, Array.size_modify]
  by_cases h1 : i = m.size
  · subst h1; simp [h]
  · simp [h1]

theorem write_push_eq (m : Mem) (c : List Cell) (w : Bool) (al : Nat) (ad : Option Nat) (p : Ptr) (l : List Cell)
    (h : p.blk = m.size) : Mem.write (m.push ⟨c.toArray, w, al, ad, 0⟩) p l = m.push ⟨(overlay c p.off l).toArray, w, al, ad, 0⟩ := by
  apply Array.ext_getElem?; intro i
  simp only [write, Array.getElem?_modify, Array.getElem?_push, h]
  by_cases h1 : i = m.size
  · subst h1; simp [cells_write]
  · simp [h1, Ne.symm h1]

theorem getD_overlay (c : List Cell) (o : Nat) (l : List Cell) (i : Nat) :
    (overlay c o l).getD i .unset = if i < c.length ∧ o ≤ i ∧ i - o < l.length then l.getD (i - o) .unset else c.getD i .unset := by
  rw [List.getD_eq_getElem?_getD, getElem?_overlay]
  by_cases h : i < c.length
  · by_cases h2 : o ≤ i ∧ i - o < l.length <;> simp [h, h2]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem list_ext_getD {l1 l2 : List Cell} (h : l1.length = l2.length)
    (e : ∀ i, i < l1.length → l1.getD i .unset = l2.getD i .unset) : l1 = l2 := by
  apply List.ext_getElem h
  intro i h1 h2
  have := e i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem overlay_overlay (c l k : List Cell) (o q : Nat) (h2 : o ≤ q) (h3 : q + k.length ≤ o + l.length)
    (h4 : o + l.length ≤ c.length) : overlay (overlay c o l) q k = overlay c o (overlay l (q - o) k) := by
  apply list_ext_getD (by simp)
  intro j hj
  simp only [length_overlay] at hj
  simp only [getD_overlay, length_overlay]
  by_cases e1 : q ≤ j ∧ j - q < k.length
  · rw [if_pos ⟨hj, e1⟩, if_pos ⟨hj, by omega, by omega⟩, if_pos ⟨by omega, by omega, by omega⟩]
    congr 1; omega
  · rw [if_neg (fun h => e1 h.2)]
    by_cases e2 : o ≤ j ∧ j - o < l.length
    · rw [if_pos ⟨hj, e2⟩, if_pos ⟨hj, e2⟩, if_neg (fun h => e1 ⟨by omega, by omega⟩)]
    · rw [if_neg (fun h => e2 h.2), if_neg (fun h => e2 h.2)]

theorem write_write_in (m : Mem) (p q : Ptr) (l k : List Cell) (h1 : q.blk = p.blk) (h2 : p.off ≤ q.off)
    (h3 : q.off + k.length ≤ p.off + l.length) (h4 : p.off + l.length ≤ m.extent p.blk) :
    (m.write p l).write q k = m.write p (overlay l (q.off - p.off) k) := by
  apply Array.ext_getElem?; intro i
  simp only [write, Array.getElem?_modify, h1]
  by_cases hi : p.blk = i
  · subst hi
    cases hb : m[p.blk]? with
    | none => simp
    | some x =>
      simp only [ite_true, Option.map_some, Option.some.injEq, cells_write, List.toList_toArray]
      have hx : p.off + l.length ≤ x.cells.toList.length := by simpa [extent, hb] using h4
      rw [overlay_overlay _ _ _ _ _ h2 h3 hx]
  · simp [hi]

theorem shrink_push (m : Mem) (x : Block) (k : Nat) (h : k ≤ m.size) : Array.shrink (m.push x) k = m.shrink k := by
  apply Array.ext_getElem?; intro i
  simp only [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract, Array.getElem?_push, Array.size_push]
  by_cases h1 : i < k
  · simp [h1, show i ≠ m.size by omega, show i < min k (m.size + 1) by omega, show i < min k m.size by omega]
  · simp [show ¬ i < min k (m.size + 1) by omega, show ¬ i < min k m.size by omega]

theorem shrink_size (m : Mem) : m.shrink m.size = m := by simp

theorem shrink_write (m : Mem) (p : Ptr) (l : List Cell) (k : Nat) : Array.shrink (m.write p l) k = Mem.write (m.shrink k) p l := by
  apply Array.ext_getElem?; intro i
  simp only [Array.shrink_eq_take, Array.take_eq_extract, write, Array.getElem?_extract, Array.getElem?_modify, Array.size_modify]
  by_cases h1 : i < min k m.size <;> by_cases h2 : p.blk = i <;> simp [h1, h2]

@[simp] theorem write_nil (m : Mem) (p : Ptr) : m.write p [] = m := by
  apply Array.ext_getElem?; intro i; simp only [write, Array.getElem?_modify]
  split <;> simp_all

theorem overlay_eq (c l : List Cell) (o : Nat) (h : o + l.length ≤ c.length) : overlay c o l = splice c o l := by
  apply list_ext_getD (by simp [splice]; omega)
  intro i hi
  simp only [length_overlay] at hi
  rw [getD_overlay]
  simp only [splice, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop, Nat.min_eq_left (show o ≤ c.length by omega)]
  by_cases h1 : i < o
  · simp [h1, show i < o + l.length by omega, show ¬ o ≤ i by omega]
  · by_cases h2 : i < o + l.length
    · simp [h1, h2, hi, show o ≤ i by omega, show i - o < l.length by omega]
    · simp [h2, show ¬ i - o < l.length by omega, show o + l.length + (i - (o + l.length)) = i by omega]

theorem ext_cells {m m' : Mem} (hs : ∀ b : Nat, m[b]?.map (fun x => (x.cells.size, x.writable, x.align, x.addr, x.past)) =
    m'[b]?.map (fun x => (x.cells.size, x.writable, x.align, x.addr, x.past))) (hc : ∀ b o, m.cell b o = m'.cell b o) : m = m' := by
  apply Array.ext_getElem?; intro b
  have h1 := hs b
  have h2 := hc b
  unfold cell at h2
  cases e : m[b]? <;> cases e' : m'[b]? <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h1 h2 ⊢
  rename_i x y
  obtain ⟨c, _, _, _, _⟩ := x; obtain ⟨d, _, _, _, _⟩ := y
  simp only at h1 h2
  obtain ⟨h0, rfl, rfl, rfl, rfl⟩ := h1
  congr 1
  apply Array.ext h0
  intro i a b
  simpa [a, b] using h2 i

theorem whole_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) :
    (m.write p l)[b]?.map (fun x => (x.cells.size, x.writable, x.align, x.addr, x.past)) =
      m[b]?.map (fun x => (x.cells.size, x.writable, x.align, x.addr, x.past)) := by
  rw [getElem?_write]
  cases m[b]? with
  | none => rfl
  | some x => by_cases h : b = p.blk <;> simp [h, foldl_set_size]

theorem shape_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) :
    (m.write p l)[b]?.map (fun x => (x.cells.size, x.writable, x.align, x.addr, if x.writable then 0 else x.past)) =
      m[b]?.map (fun x => (x.cells.size, x.writable, x.align, x.addr, if x.writable then 0 else x.past)) := by
  rw [getElem?_write]
  cases m[b]? with
  | none => rfl
  | some x => by_cases h : b = p.blk <;> simp [h, foldl_set_size]

theorem write_comm (m : Mem) (p q : Ptr) (l k : List Cell)
    (h : p.blk ≠ q.blk ∨ p.off + l.length ≤ q.off ∨ q.off + k.length ≤ p.off) :
    (m.write q k).write p l = (m.write p l).write q k := by
  apply ext_cells (fun b => by simp only [whole_write])
  intro b o
  simp only [cell_write, extent_write]
  split <;> split <;> first | rfl | omega

theorem write_cover (m : Mem) (p q : Ptr) (l k : List Cell) (h1 : q.blk = p.blk) (h2 : p.off ≤ q.off)
    (h3 : q.off + k.length ≤ p.off + l.length) : (m.write q k).write p l = m.write p l := by
  apply ext_cells (fun b => by simp only [whole_write])
  intro b o
  simp only [cell_write, extent_write]
  split
  · rfl
  · split
    · omega
    · rfl

/-- Only the block and the offset of a pointer count. -/
theorem write_ptr (m : Mem) {p q : Ptr} (l : List Cell) (h1 : p.blk = q.blk) (h2 : p.off = q.off) : m.write p l = m.write q l := by
  simp only [write, h1, h2]
@[simp] theorem length_read (m : Mem) (p : Ptr) (n : Nat) : (m.read p n).length = n := by simp [read]

theorem write_read (m : Mem) (p : Ptr) (n : Nat) : m.write p (m.read p n) = m := by
  apply ext_cells (fun b => by simp only [whole_write])
  intro b o
  simp only [cell_write, length_read]
  split
  · rename_i h
    obtain ⟨rfl, h1, h2, _⟩ := h
    simp [read, List.getD_eq_getElem?_getD, List.getElem?_range h2, show p.off + (o - p.off) = o by omega]
  · rfl

theorem write_adjoin (m : Mem) (p q : Ptr) (l k : List Cell) (h1 : q.blk = p.blk) (h2 : q.off = p.off + l.length) :
    (m.write p l).write q k = m.write p (l ++ k) := by
  apply ext_cells (fun b => by simp only [whole_write])
  intro b o
  simp only [cell_write, extent_write, List.length_append, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases a : b = q.blk ∧ q.off ≤ o ∧ o - q.off < k.length ∧ o < m.extent b
  · rw [if_pos a, if_pos (by omega), if_neg (by omega)]; congr 2; omega
  · rw [if_neg a]
    by_cases c : b = p.blk ∧ p.off ≤ o ∧ o - p.off < l.length ∧ o < m.extent b
    · rw [if_pos c, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]

theorem read_in (m : Mem) (p q : Ptr) (n k : Nat) (h1 : q.blk = p.blk) (h2 : p.off ≤ q.off) (h3 : q.off + n ≤ p.off + k) :
    m.read q n = slice (m.read p k) (q.off - p.off) n := by
  apply List.ext_getElem (by simp [slice]; omega)
  intro i hi _
  simp only [slice, read, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, h1]
  congr 1; omega

theorem read_add (m : Mem) (p : Ptr) (n k : Nat) : m.read p (n + k) = m.read p n ++ m.read { p with off := p.off + n } k := by
  simp only [read, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro i _; simp [Nat.add_assoc]

theorem aligned_one (m : Mem) (b o : Nat) (h : b < m.size) : m.aligned b o 1 = true := by
  simp only [aligned, Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, Block.aligned]
  split <;> simp [Nat.mod_one]

theorem aligned_of (m : Mem) {b b' o o' al al' : Nat} (h : m.aligned b o al = true) (hb : b' = b) (hd : al % al' = 0)
    (ho : o' % al' = o % al') : m.aligned b' o' al' = true := by
  subst hb
  have hd := Nat.dvd_of_mod_eq_zero hd
  simp only [aligned] at h ⊢
  cases e : m[b']? with
  | none => simp [e] at h
  | some x =>
    simp only [e, Option.map_some, Option.getD_some, Block.aligned] at h ⊢
    split at h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    · rw [Nat.add_mod, ho, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero h))
    · exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero h.1)),
        ho ▸ Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero h.2))⟩

theorem shrink_of_le (m : Mem) (k : Nat) (h : m.size ≤ k) : m.shrink k = m := by
  simp [Array.extract_eq_self_of_le h]

theorem ne_of_opened {m : Mem} {a b : Nat} (h : m.opened a = true) (k : m.opened b = false) : a ≠ b := by
  rintro rfl; simp [h] at k

end Mem

@[simp] theorem length_bytes (l : Bytes) : (bytes l).length = l.length := by simp [bytes]
@[simp] theorem length_le (n x : Nat) : (le n x).length = n := by simp [le]

theorem encode_int (n x : Nat) : encode n (.int x) = some (bytes (le n x)) := by
  simp [encode, bytes, le]

theorem number_bytes : ∀ l : Bytes, number (bytes l) = some (unle l)
  | [] => rfl
  | b :: r => by
    show number (.byte b :: bytes r) = _
    rw [number, number_bytes r]; rfl

theorem decode_bytes (l : Bytes) : decode (bytes l) = some (.int (unle l)) := by
  cases l with
  | nil => rfl
  | cons b r =>
    show decode (.byte b :: bytes r) = _
    simp only [decode, number, number_bytes]; rfl

theorem le_succ (n x : Nat) : le (n + 1) x = UInt8.ofNat x :: le n (x / 256) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.shiftRight_zero]
  congr 1
  apply List.map_congr_left; intro i _
  simp only [Function.comp_apply]
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 8]

theorem unle_le (n x : Nat) : unle (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [le, unle, Nat.mod_one]
  | succ n ih =>
    rw [le_succ, unle, ih, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256,
      Nat.mod_mul]

theorem le_unle : ∀ l : Bytes, le l.length (unle l) = l
  | [] => rfl
  | b :: r => by
    have hb := b.toNat_lt
    have h1 : (b.toNat + 256 * unle r) / 256 = unle r := by omega
    have h2 : UInt8.ofNat (b.toNat + 256 * unle r) = b := by
      apply UInt8.toNat_inj.1; rw [UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]; omega
    rw [List.length_cons, le_succ, unle, h1, h2, le_unle r]

end NistP.Edge
