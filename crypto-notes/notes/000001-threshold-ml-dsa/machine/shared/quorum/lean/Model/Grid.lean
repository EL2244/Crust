import Model.Base
/-! Products in columns: relation b + j of a column stands in piece j. -/
namespace MM.Grid
open Lean.Grind MM
variable {E α β : Type} [Field E]

/-- The columns (relations before, end of the segment, number of the product) of segments (relations, products of each) after b relations. -/
def cols (m : Nat) : List (Nat × Nat) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | s :: l, b => ((List.range ((s.1 + m - 1) / m)).flatMap fun a => (List.range s.2).map fun i => (b + m * a, b + s.1, i)) ++ cols m l (b + s.1)
/-- Entry j of column z: a product, after the number of relations before the column. -/
def entry (pr : Nat → List α) (j : Nat) (z : Nat × Nat × Nat) : Option (Nat × α) :=
  if z.1 + j < z.2.1 then (pr (z.1 + j))[z.2.2]?.map fun p => (z.1, p) else none
/-- Place n j + e is entry j of column e. -/
def place (m n : Nat) (seg : List (Nat × Nat)) (pr : Nat → List α) (t : Nat) : Option (Nat × α) :=
  if t / n < m then entry pr (t / n) ((cols m seg 0).getD (t % n) (0, 0, 0)) else none

def width (m : Nat) (seg : List (Nat × Nat)) : Nat := (seg.map fun s => (s.1 + m - 1) / m * s.2).sum
def Wide (w : Nat → Nat) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | s :: l, b => (∀ r, r < s.1 → w (b + r) ≤ s.2) ∧ Wide w l (b + s.1)
/-- n columns of m entries take R relations with w r products each. -/
structure Takes (m n R : Nat) (seg : List (Nat × Nat)) (w : Nat → Nat) : Prop where
  pos : 0 < m
  room : width m seg ≤ n
  all : (seg.map (·.1)).sum = R
  wide : Wide w seg 0
def spread (seg : List (Nat × Nat)) : List Nat := seg.flatMap fun s => List.replicate s.1 s.2

theorem sum_same (l : List α) (k : Nat) : (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem cols_length (m : Nat) : ∀ (l : List (Nat × Nat)) (b : Nat), (cols m l b).length = width m l
  | [], _ => rfl
  | s :: l, b => by
    rw [cols, List.length_append, cols_length m l, List.length_flatMap]
    simp only [List.length_map, List.length_range, sum_same, width, List.map_cons, List.sum_cons]
theorem width_le (m : Nat) : ∀ l : List (Nat × Nat), (m + 1) * width (m + 1) l ≤ (l.map fun s => s.1 * s.2).sum + m * (l.map (·.2)).sum
  | [] => Nat.zero_le _
  | s :: l => by
    have a := width_le m l
    have b := Nat.mul_le_mul_right s.2 (Nat.mul_div_le (s.1 + m) (m + 1))
    simp only [width, List.map_cons, List.sum_cons, ← Nat.add_assoc, Nat.add_sub_cancel] at a ⊢
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add m]
    rw [Nat.add_mul s.1] at b
    omega
theorem Wide.mono {w w' : Nat → Nat} : ∀ {l : List (Nat × Nat)} {b : Nat}, Wide w l b → (∀ r, b ≤ r → w' r ≤ w r) → Wide w' l b
  | [], _, _, _ => trivial
  | _ :: _, _, h, e => ⟨fun r hr => Nat.le_trans (e _ (Nat.le_add_right ..)) (h.1 r hr), h.2.mono fun r hr => e r (by omega)⟩
theorem Takes.mono {m n R seg} {w w' : Nat → Nat} (h : Takes m n R seg w) (e : ∀ r, w' r ≤ w r) : Takes m n R seg w' :=
  ⟨h.pos, h.room, h.all, h.wide.mono fun r _ => e r⟩
theorem wide_spread : ∀ (l : List (Nat × Nat)) (b : Nat), Wide (fun r => (spread l).getD (r - b) 0) l b
  | [], _ => trivial
  | s :: l, b => ⟨fun r hr => by
      simp [spread, List.getD_eq_getElem?_getD, List.getElem?_append_left, hr],
    (wide_spread l (b + s.1)).mono fun r hr => by
      simp only [spread, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, Nat.sub_sub]
      exact Nat.le_refl _⟩
theorem spread_length (l : List (Nat × Nat)) : (spread l).length = (l.map (·.1)).sum := by
  simp only [spread, List.length_flatMap, List.length_replicate]

theorem place_at {m n j e : Nat} (hj : j < m) (h : e < n) (seg) (pr : Nat → List α) :
    place m n seg pr (n * j + e) = entry pr j ((cols m seg 0).getD e (0, 0, 0)) := by
  rw [place, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h, if_pos hj]
theorem place_mem {m n seg t} {pr : Nat → List α} {p} (h : place m n seg pr t = some p) : ∃ r, p.2 ∈ pr r := by
  unfold place entry at h
  split at h
  · split at h
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, List.mem_of_getElem? hq⟩
    · cases h
  · cases h
theorem place_map (m n seg t) (pr : Nat → List α) (f : α → β) :
    place m n seg (fun r => (pr r).map f) t = (place m n seg pr t).map fun p => (p.1, f p.2) := by
  unfold place entry
  split
  · split
    · rw [List.getElem?_map, Option.map_map, Option.map_map]; rfl
    · rfl
  · rfl

theorem cut (n N : Nat) (h : n ≤ N) (f : Nat → E) : lsum (List.range N) (fun r => if r < n then f r else 0) = lsum (List.range n) f := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  induction d with
  | zero => exact lsum_congr fun r hr => if_pos (List.mem_range.1 hr)
  | succ d ih => rw [← Nat.add_assoc, lsum_range_succ, ih (by omega), if_neg (by omega), Semiring.add_zero]
theorem split (a b : Nat) (f : Nat → E) : lsum (List.range (a + b)) f = lsum (List.range a) f + lsum (List.range b) fun r => f (a + r) := by
  rw [List.range_add, lsum_append, lsum_map]
theorem blocks (A m : Nat) (f : Nat → E) : lsum (List.range (m * A)) f = lsum (List.range A) fun a => lsum (List.range m) fun j => f (m * a + j) := by
  induction A with
  | zero => rfl
  | succ A ih => rw [Nat.mul_succ, split, ih, lsum_range_succ]
theorem by_index (f : Option α → E) (z : f none = 0) : ∀ (l : List α) (n : Nat), l.length ≤ n →
    lsum (List.range n) (fun i => f l[i]?) = lsum l fun a => f (some a)
  | [], _, _ => lsum_eq_zero fun _ _ => z
  | _ :: _, 0, h => nomatch h
  | a :: l, n + 1, h => by rw [lsum_range_succ', lsum_cons, ← by_index f z l n (Nat.le_of_succ_le_succ h)]; rfl

variable (γ : E) (o : Nat) (f : α → E) (pr : Nat → List α)
/-- The value of an entry with the weight of its column, after o relations of another list. -/
def val (x : Option (Nat × α)) : E := x.elim 0 fun p => γ ^ (o + p.1 + 1) * f p.2

theorem seg {m : Nat} (hm : 0 < m) (b n k : Nat) (hk : ∀ r, r < n → (pr (b + r)).length ≤ k) :
    lsum (List.range m) (fun j => γ ^ j * lsum ((List.range ((n + m - 1) / m)).flatMap fun a => (List.range k).map fun i => (b + m * a, b + n, i))
        fun z => val γ o f (entry pr j z))
      = lsum (List.range n) fun r => γ ^ (o + (b + r) + 1) * lsum (pr (b + r)) f := by
  have c : n ≤ m * ((n + m - 1) / m) := by have := Nat.div_add_mod (n + m - 1) m; have := Nat.mod_lt (n + m - 1) hm; omega
  rw [← cut n _ c, blocks, lsum_comm]
  refine lsum_congr fun j _ => ?_
  rw [lsum_flatMap, ← lsum_mul_left]
  refine lsum_congr fun a _ => ?_
  rw [lsum_map]
  by_cases e : m * a + j < n
  · rw [if_pos e, lsum_congr (g := fun i => val γ o f ((pr (b + (m * a + j)))[i]?.map fun p => (b + m * a, p))) fun i _ => by
      simp only [entry]; rw [if_pos (by omega), Nat.add_assoc b],
      by_index (fun x => val γ o f (x.map fun p => (b + m * a, p))) rfl _ _ (hk _ e),
      show o + (b + (m * a + j)) + 1 = j + (o + (b + m * a) + 1) by omega, Semiring.pow_add γ j, Semiring.mul_assoc, ← lsum_mul_left _ (γ ^ (o + _ + 1))]
    rfl
  · rw [if_neg e, lsum_eq_zero fun i _ => by simp only [entry]; rw [if_neg (by omega)]; rfl, Semiring.mul_zero]
theorem segs {m : Nat} (hm : 0 < m) : ∀ (l : List (Nat × Nat)) (b : Nat), Wide (fun r => (pr r).length) l b →
    lsum (List.range m) (fun j => γ ^ j * lsum (cols m l b) fun z => val γ o f (entry pr j z))
      = lsum (List.range (l.map (·.1)).sum) fun r => γ ^ (o + (b + r) + 1) * lsum (pr (b + r)) f
  | [], _, _ => lsum_eq_zero fun j _ => Semiring.mul_zero _
  | s :: l, b, h => by
    have ih := segs hm l (b + s.1) h.2
    rw [List.map_cons, List.sum_cons, split, ← seg γ o f pr hm b s.1 s.2 h.1]
    simp only [← Nat.add_assoc b s.1]
    rw [← ih, ← lsum_add]
    exact lsum_congr fun j _ => by simp only [cols]; rw [lsum_append, Semiring.left_distrib]
/-- The pieces, weighed by γ^j, give relation r the weight γ^(o + r + 1). -/
theorem weighed {m n N R seg} (h : Takes m n R seg fun r => (pr r).length) (hn : n ≤ N) :
    lsum (List.range m) (fun j => γ ^ j * lsum (List.range n) fun e => val γ o f (place m N seg pr (N * j + e)))
      = lsum (List.range R) fun r => γ ^ (o + r + 1) * lsum (pr r) f := by
  have := segs γ o f pr h.pos seg 0 h.wide
  simp only [Nat.zero_add, h.all] at this
  rw [← this]
  refine lsum_congr fun j hj => congrArg _ ?_
  refine Eq.trans ?_ (by_index (fun x => val γ o f (entry pr j (x.getD (0, 0, 0)))) (by simp [entry, val]) (cols m seg 0) n (cols_length m seg 0 ▸ h.room))
  exact lsum_congr fun e he => by rw [place_at (List.mem_range.1 hj) (Nat.lt_of_lt_of_le (List.mem_range.1 he) hn), List.getD_eq_getElem?_getD]
end MM.Grid
