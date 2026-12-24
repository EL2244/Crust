import Selection.Proof.Count.Share
import Selection.Proof.MqomOne.Share
/-! Index vectors with long openings name counted sets of leaves. -/
namespace Selection.MqomOne
open Faest Faest.Enum Ratio Count Selection.Mqom

/-- The numbers of the leaves of `heap n d v`, from the left. -/
def named (n : Nat) : (d v : Nat) → List Nat
  | 0, v => [v]
  | d + 1, v => if v < n then named n d (2 * v) ++ named n d (2 * v + 1) else [v]

theorem length_named (n d v) : (named n d v).length = (heap n d v).size := by
  fun_induction named n d v <;> simp [heap, Shape.size, *]

def chosen (f : Nat → Bool) (l : List Nat) (st : Nat) : List Nat := ((l.zipIdx st).filter (f ·.2)).map (·.1)

theorem mem_shapes {n a : Nat} (f : Nat → Bool) (d v st dep : Nat) (h0 : 0 < v) (hn : n ≤ v * 2 ^ d) (ha : dep + d ≤ a) :
    let m := Heap.ofFn f (heap n d v) st
    let ls := chosen f (named n d v) st
    if m.hidden then ∃ e, (ls, e) ∈ shapes n a dep v ∧ e + m.cover + ls.length + dep = a * ls.length + 2
    else ls = [] ∧ m.cover = 1 := by
  have leaf (v st dep) (hv : ¬v < n) (ha : dep ≤ a) : let m := Heap.ofFn f .leaf st
      let ls := chosen f [v] st
      if m.hidden then ∃ e, (ls, e) ∈ shapes n a dep v ∧ e + m.cover + ls.length + dep = a * ls.length + 2
      else ls = [] ∧ m.cover = 1 := by
    rw [shapes, ite_eq_right (c := 0 < v ∧ v < n) fun h => hv h.2]
    cases h : f st <;> simp [Heap.ofFn, Heap.hidden, Heap.cover, chosen, h]
    omega
  induction d generalizing v st dep with
  | zero => exact leaf v st dep (by omega) ha
  | succ d ih =>
    by_cases hv : v < n
    · have hn : n ≤ 2 * v * 2 ^ d := by rwa [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm v] at hn
      have il := ih (2 * v) st (dep + 1) (by omega) hn (by omega)
      have ir := ih (2 * v + 1) (st + (heap n d (2 * v)).size) (dep + 1) (by omega) (by rw [Nat.add_mul]; omega) (by omega)
      have e : chosen f (named n d (2 * v) ++ named n d (2 * v + 1)) st =
          chosen f (named n d (2 * v)) st ++ chosen f (named n d (2 * v + 1)) (st + (heap n d (2 * v)).size) := by
        simp only [chosen, List.zipIdx_append, List.filter_append, List.map_append, length_named]
      rw [heap, named, ite_eq_left hv, ite_eq_left hv, shapes, ite_eq_left (c := 0 < v ∧ v < n) ⟨h0, hv⟩, e]
      simp only [Heap.ofFn, Heap.hidden, Heap.cover, List.mem_append, List.mem_flatMap, List.mem_map, List.length_append,
        Nat.mul_add] at il ir ⊢
      generalize Heap.ofFn f _ st = l, Heap.ofFn f _ (st + _) = r at il ir ⊢
      cases hl : l.hidden <;> cases hr : r.hidden <;> simp only [hl, hr, ite_true, Bool.false_eq_true, ite_false,
        Bool.or_false, Bool.or_true] at il ir ⊢
      · simp [il.1, ir.1]
      · obtain ⟨e, h1, h2⟩ := ir
        exact ⟨e, .inl (.inr (by simpa [il.1] using h1)), by simp only [il.1, il.2, List.length_nil]; omega⟩
      · obtain ⟨e, h1, h2⟩ := il
        exact ⟨e, .inl (.inl (by simpa [ir.1] using h1)), by simp only [ir.1, ir.2, List.length_nil]; omega⟩
      · obtain ⟨e, h1, h2⟩ := il
        obtain ⟨e', h3, h4⟩ := ir
        exact ⟨_, .inr ⟨_, h1, _, h3, rfl⟩, by omega⟩
    · rw [heap, named, ite_eq_right hv, ite_eq_right hv]
      exact leaf v st dep hv (by omega)

/-- The number of leaf `j` in a tree with `n` leaves, where `n ≤ B < 2 n` and `B` is a power of two. -/
def node (n B j : Nat) : Nat := if j < 2 * n - B then B + j else j + (B - n)

/-- The number of leaves to the left of place `u` in the lowest level. -/
def before (n B u : Nat) : Nat := if u ≤ 2 * n then u - B else 2 * n - B + (u - 2 * n) / 2

theorem named_eq {n B : Nat} (h1 : n ≤ B) (h2 : B < 2 * n) (d v : Nat) (hv : v < 2 * n) (h3 : B ≤ v * 2 ^ d)
    (h4 : (v + 1) * 2 ^ d ≤ 2 * B) :
    named n d v = (List.range' (before n B (v * 2 ^ d)) (before n B ((v + 1) * 2 ^ d) - before n B (v * 2 ^ d))).map
      (node n B) := by
  have one {a b v} (h : b = a + 1) (h' : node n B a = v) : [v] = (List.range' a (b - a)).map (node n B) := by
    simp [h, h']
  induction d generalizing v with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at h3 h4 ⊢
    exact one (by simp only [before]; split <;> split <;> omega) (by simp only [node, before]; split <;> split <;> omega)
  | succ d ih =>
    have e (v) : v * 2 ^ (d + 1) = 2 * v * 2 ^ d := by rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm v]
    have e' : 2 * (v + 1) = 2 * v + 1 + 1 := by omega
    have p := Nat.two_pow_pos d
    rw [e] at h3
    rw [e, e'] at h4
    rw [named, e, e, e']
    split
    · rw [ih (2 * v) (by omega) h3 (by simp only [Nat.add_mul] at *; omega),
        ih (2 * v + 1) (by omega) (by simp only [Nat.add_mul] at *; omega) h4, ← List.map_append]
      simp only [Nat.add_mul, Nat.one_mul]
      generalize 2 * v * 2 ^ d = u
      generalize 2 ^ d = x
      have m (a b) (h : a ≤ b) : before n B a ≤ before n B b := by simp only [before]; split <;> split <;> omega
      have := m u (u + x) (by omega)
      have := m (u + x) (u + x + x) (by omega)
      generalize before n B u = a, before n B (u + x) = b, before n B (u + x + x) = c at *
      rw [show c - a = b - a + (c - b) by omega, ← List.range'_append_1, show a + (b - a) = b by omega]
    · obtain rfl : d = 0 := by
        cases d with
        | zero => rfl
        | succ d =>
          have := Nat.mul_le_mul_left (2 * v + 1 + 1) (show 2 ≤ 2 ^ (d + 1) by have := Nat.two_pow_pos d; omega)
          omega
      simp only [Nat.pow_zero, Nat.mul_one] at *
      exact one (by simp only [before]; split <;> split <;> omega) (by simp only [node, before]; split <;> split <;> omega)

variable {P : Mqom.Params}

theorem depth_fits : leafCount P ≤ 2 ^ depth P ∧ 2 ^ depth P < 2 * leafCount P := by cases P <;> decide

abbrev leafNode (P : Mqom.Params) : Nat → Nat := node (leafCount P) (2 ^ depth P)

def marks (i : Indices P) (j : Nat) : Bool := (i.getD (j % P.tau) 0).toNat == j / P.tau

def hiddenNodes (i : Indices P) : List Nat := ((List.range (leafCount P)).filter (marks i)).map (leafNode P)

theorem chosen_eq (i : Indices P) : chosen (marks i) (named (leafCount P) (depth P) 1) 0 = hiddenNodes i := by
  obtain ⟨h1, h2⟩ := depth_fits (P := P)
  have p := Nat.two_pow_pos (depth P)
  rw [named_eq h1 h2 _ 1 (by omega) (by omega) (by omega), show before _ _ (1 * _) = 0 by simp only [before]; split <;> omega,
    show before _ _ ((1 + 1) * _) - 0 = leafCount P by simp only [before]; split <;> omega, chosen, hiddenNodes,
    ← List.range_eq_range', show ((List.range (leafCount P)).map (leafNode P)).zipIdx =
      (List.range (leafCount P)).map fun j => (leafNode P j, j) from List.ext_getElem (by simp) (by simp),
    List.filter_map, List.map_map]
  rfl

theorem leaf_place {i e : Nat} (he : e < P.tau) : (P.tau * i + e) % P.tau = e ∧ (P.tau * i + e) / P.tau = i :=
  ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he], by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt he, Nat.add_zero]⟩

theorem mem_marks {i : Indices P} {e : Nat} (he : e < P.tau) :
    P.tau * (i.getD e 0).toNat + e ∈ (List.range (leafCount P)).filter (marks i) := by
  have := Nat.mul_le_mul_left P.tau (show (i.getD e 0).toNat + 1 ≤ 2 ^ P.ell from BitVec.isLt _)
  refine List.mem_filter.2 ⟨List.mem_range.2 (by rw [Nat.mul_add] at this; unfold leafCount; omega), ?_⟩
  rw [marks, (leaf_place he).1, (leaf_place he).2, beq_iff_eq]

theorem counted {a Q : Nat} (ha : depth P ≤ a) (hQ : a * P.tau + 2 ≤ Q + tOpen P + P.tau) (i : Indices P)
    (h : ¬(mask i).cover ≤ tOpen P) :
    ∃ s ∈ shapes (leafCount P) a 0 1, Counted P.tau Q s ∧ s.1 = hiddenNodes i := by
  have hs := mem_shapes (n := leafCount P) (a := a) (marks i) (depth P) 1 0 0 (by decide)
    (by have := (depth_fits (P := P)).1; omega) (by omega)
  have hl : ((List.range (leafCount P)).filter (marks i)).length ≤
      ((List.range P.tau).map fun e => P.tau * (i.getD e 0).toNat + e).length := by
    refine (List.nodup_range.sublist List.filter_sublist).length_le_of_subset fun j hj => ?_
    have := beq_iff_eq.1 (List.mem_filter.1 hj).2
    exact List.mem_map.2 ⟨j % P.tau, List.mem_range.2 (Nat.mod_lt _ (by cases P <;> decide)), by rw [this, Nat.div_add_mod]⟩
  change ¬(Heap.ofFn (marks i) (heap (leafCount P) (depth P) 1) 0).cover ≤ _ at h
  rw [chosen_eq] at hs
  have hm (c) (hc : c < P.tau) : ∃ v ∈ hiddenNodes i, v % P.tau = c := by
    let e := (c + (P.tau - 1) * 2 ^ depth P) % P.tau
    refine ⟨_, List.mem_map_of_mem (mem_marks (e := e) (Nat.mod_lt _ (by omega))), ?_⟩
    generalize (i.getD e 0).toNat = x
    simp only [e, leafNode, node]
    clear hs hl h hQ ha e i
    split <;> clear ‹_› <;> cases P <;> simp only [leafCount, Mqom.Params.tau, Mqom.Params.ell, depth] at hc ⊢ <;> omega
  replace hl : (hiddenNodes i).length ≤ P.tau := by simpa [hiddenNodes] using hl
  have ht : 1 ≤ a ∧ 2 ≤ tOpen P := by cases P <;> simp only [depth, tOpen] at ha ⊢ <;> omega
  generalize Heap.ofFn _ _ _ = m, hiddenNodes i = l at h hs hl hm ⊢
  dsimp only at hs
  split at hs
  · obtain ⟨e, h1, h2⟩ := hs
    refine ⟨_, h1, ⟨hm, ?_⟩, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have := Nat.mul_le_mul_left a hl
    simp only [Nat.add_mul, Nat.one_mul] at h2 hQ ⊢; omega
  · omega

theorem marks_inj {i i' : Indices P} (h : hiddenNodes i = hiddenNodes i') : i = i' := by
  ext1 e he
  have h0 := List.mem_map_of_mem (f := leafNode P) (mem_marks (i := i) he)
  have h5 := List.mem_range.1 (List.mem_filter.1 (mem_marks (i := i) he)).1
  rw [← hiddenNodes, h] at h0
  obtain ⟨j, h1, h2⟩ := List.mem_map.1 h0
  obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
  obtain rfl : j = P.tau * (i.getD e 0).toNat + e := by
    have := List.mem_range.1 h3
    have := depth_fits (P := P)
    simp only [leafNode, node] at h2; split at h2 <;> split at h2 <;> omega
  rw [marks, beq_iff_eq, (leaf_place he).1, (leaf_place he).2] at h4
  simpa [Vector.getD, he] using (BitVec.eq_of_toNat_eq h4).symm

theorem long_le {a Q c : Nat} (ha : depth P ≤ a) (hQ : a * P.tau + 2 ≤ Q + tOpen P + P.tau)
    (hc : count P.tau Q (shapes (leafCount P) a 0 1) ≤ c) : 1 - share P ≤ c / ((2 ^ P.ell) ^ P.tau : Nat) := by
  let long (i : Indices P) : Bool := ¬(mask i).cover ≤ tOpen P
  have h1 := Nat.le_trans (length_le_count (xs := elems.filter long) (nodup.sublist List.filter_sublist) _
    (fun _ _ _ _ => marks_inj) fun i hi => counted ha hQ i (of_decide_eq_true (List.mem_filter.1 hi).2)) hc
  have h2 := avg_ind_le_length (p := fun i => ¬(mask (P := P) i).cover ≤ tOpen P) (elems.filter long) fun i h =>
    List.mem_filter.2 ⟨complete i, decide_eq_true h⟩
  rw [card_vector, card_bitVec] at h2
  rw [← avg_long, reg_indicesOf fun i => ind (¬(mask i).cover ≤ tOpen P)]
  exact Rat.le_trans h2 (div_le_div_right' Rat.natCast_nonneg (by exact_mod_cast h1))

end Selection.MqomOne
