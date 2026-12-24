import Faest.Proof.TreeOpen
/-! Shapes of `leaves`, `streams`, `openedComs`; the honest opening reconstructs them. -/
namespace Faest
namespace Ctx
variable {C : Ctx}

theorem range_map_zipIdx_map {α β : Type} (n : Nat) (f : Nat → α) (g : α × Nat → β) :
    ((List.range n).map f).zipIdx.map g = (List.range n).map fun i => g (f i, i) := by
  apply List.ext_getElem <;> simp

theorem range_map_getD {α : Type} {n i : Nat} (f : Nat → α) (d : α) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by simp [List.getD_eq_getElem?_getD, h]

theorem range_map_congr {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem range_map_set {α : Type} (n : Nat) (f : Nat → α) (t : Nat) (v : α) :
    ((List.range n).map f).set t v = (List.range n).map fun j => if j = t then v else f j := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    by_cases e : t = j
    · simp [e]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

theorem vector_ofFn_getD {α : Type} {n i : Nat} (f : Fin n → α) (d : α) (h : i < n) :
    (Vector.ofFn f).getD i d = f ⟨i, h⟩ := by simp [Vector.getD, h]

/-- Seed and commitment of leaf `(i, j)`. -/
def leafAt (C : Ctx) (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128) (k : Array C.Key) (i j : Nat) :
    C.Key × C.Com := C.leafCommit uh iv i (k.getD (C.P.pos i j) 0)

variable (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128)

theorem leaves_eq (k : Array C.Key) : C.leaves uh iv k =
    (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map (C.leafAt uh iv k i) := rfl

@[simp] theorem leaves_length (k : Array C.Key) : (C.leaves uh iv k).length = C.P.tau := by
  simp [leaves]

theorem leaves_getD (k : Array C.Key) {i : Nat} (hi : i < C.P.tau) :
    (C.leaves uh iv k).getD i [] = (List.range (C.P.N i)).map (C.leafAt uh iv k i) :=
  range_map_getD _ _ hi

theorem leaves_getD_getD (k : Array C.Key) {i j : Nat} (hi : i < C.P.tau) (hj : j < C.P.N i)
    (d : C.Key × C.Com) : ((C.leaves uh iv k).getD i []).getD j d = C.leafAt uh iv k i j := by
  rw [leaves_getD uh iv k hi, range_map_getD _ _ hj]

theorem leaves_coms_eq (k : Array C.Key) : (C.leaves uh iv k).map (·.map (·.2)) =
    (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map fun j => (C.leafAt uh iv k i j).2 := by
  simp [leaves_eq, Function.comp_def]

theorem streams_leaves (k : Array C.Key) : C.streams iv (C.leaves uh iv k) =
    (List.range C.P.tau).map fun i =>
      (List.range (C.P.N i)).map fun j => C.stream iv i (C.leafAt uh iv k i j).1 := by
  rw [streams, leaves_eq, range_map_zipIdx_map]; simp [Function.comp_def]

theorem openedComs_leaves (δ : C.Chal) (hid : Vector C.Com C.P.tau) (k : Array C.Key) :
    C.openedComs δ hid (C.leaves uh iv k) = (List.range C.P.tau).map fun i =>
      (List.range (C.P.N i)).map fun j =>
        if j = C.idx δ i then hid.getD i 0 else (C.leafAt uh iv k i j).2 := by
  rw [openedComs, leaves_eq, range_map_zipIdx_map]
  simp only [List.map_map, range_map_set, Function.comp_def]

/-- The stream lists of `treeBody`. -/
theorem streams_set_leaves (δ : C.Chal) (hid : Vector C.Stream C.P.tau) (k : Array C.Key) :
    ((C.streams iv (C.leaves uh iv k)).zipIdx.map fun (l, i) => l.set (C.idx δ i) (hid.getD i 0)) =
      (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map fun j =>
        if j = C.idx δ i then hid.getD i 0 else C.stream iv i (C.leafAt uh iv k i j).1 := by
  rw [streams_leaves, range_map_zipIdx_map]
  simp only [range_map_set]

/-- A list of lists of the shape `τ × N_i`. -/
def Shaped (C : Ctx) {α : Type} (R : List (List α)) : Prop :=
  R.length = C.P.tau ∧ ∀ i, i < C.P.tau → (R.getD i []).length = C.P.N i

omit uh iv in
theorem shaped_range {α : Type} (f : Nat → Nat → α) :
    C.Shaped ((List.range C.P.tau).map fun i => (List.range (C.P.N i)).map (f i)) :=
  ⟨by simp, fun i hi => by rw [range_map_getD _ _ hi]; simp⟩

theorem shaped_streams (k : Array C.Key) : C.Shaped (C.streams iv (C.leaves uh iv k)) := by
  rw [streams_leaves]; exact shaped_range _
theorem shaped_openedComs (δ : C.Chal) (hid : Vector C.Com C.P.tau) (k : Array C.Key) :
    C.Shaped (C.openedComs δ hid (C.leaves uh iv k)) := by
  rw [openedComs_leaves]; exact shaped_range _

section Honest
variable (hP : ParamsOK C.P) (r : C.Key) (δ : C.Chal) {nodes : List C.Key}
  (hn : nodes.take (C.revealed δ).length =
    (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0)
include hP hn

theorem leafAt_honest {i j : Nat} (hi : i < C.P.tau) (hj : j < C.P.N i) (hne : j ≠ C.idx δ i) :
    C.leafAt uh iv (C.openedKeys iv δ nodes) i j = C.leafAt uh iv (C.fullKeys iv r) i j := by
  unfold leafAt
  rw [openedKeys_honest hP iv r δ hn (Params.pos_lt hP hi hj)]
  cases h : C.hidden δ (C.P.pos i j)
  · rfl
  · exact absurd ((hidden_pos_iff hP δ hi hj).1 h) hne

theorem openedComs_honest {hid : Vector C.Com C.P.tau}
    (hh : ∀ i, i < C.P.tau → hid.getD i 0 = (C.leafAt uh iv (C.fullKeys iv r) i (C.idx δ i)).2) :
    C.openedComs δ hid (C.leaves uh iv (C.openedKeys iv δ nodes)) =
      (C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)) := by
  rw [openedComs_leaves, leaves_coms_eq]
  refine range_map_congr fun i hi => range_map_congr fun j hj => ?_
  split
  · next e => rw [hh i hi, e]
  · next e => rw [leafAt_honest uh iv hP r δ hn hi hj e]

theorem streams_set_honest {hid : Vector C.Stream C.P.tau}
    (hh : ∀ i, i < C.P.tau →
      hid.getD i 0 = C.stream iv i (C.leafAt uh iv (C.fullKeys iv r) i (C.idx δ i)).1) :
    ((C.streams iv (C.leaves uh iv (C.openedKeys iv δ nodes))).zipIdx.map
        fun (l, i) => l.set (C.idx δ i) (hid.getD i 0)) =
      C.streams iv (C.leaves uh iv (C.fullKeys iv r)) := by
  rw [streams_set_leaves, streams_leaves]
  refine range_map_congr fun i hi => range_map_congr fun j hj => ?_
  split
  · next e => rw [hh i hi, e]
  · next e => rw [leafAt_honest uh iv hP r δ hn hi hj e]

end Honest

omit uh iv

/-- Zero padding to `T` entries, as in `sign` and `simSign`. -/
theorem pad_toList {n T : Nat} (l : List (BitVec n)) (h : l.length ≤ T) :
    (Vector.ofFn fun t : Fin T => l.getD t 0).toList = l ++ List.replicate (T - l.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
    by_cases hi : i < l.length
    · simp [List.getElem_append_left hi, hi]
    · simp [List.getElem_append_right (Nat.le_of_not_lt hi), Nat.le_of_not_lt hi]

theorem pad_take {n T : Nat} (l : List (BitVec n)) (h : l.length ≤ T) :
    (Vector.ofFn fun t : Fin T => l.getD t 0).toList.take l.length = l := by
  rw [pad_toList l h, List.take_left]

theorem openingOk_pad (δ : C.Chal) {l : List C.Key} (hl : l.length = (C.revealed δ).length)
    (h : (C.revealed δ).length ≤ C.P.Topen) :
    C.openingOk δ (Vector.ofFn fun t : Fin C.P.Topen => l.getD t 0).toList = true := by
  rw [pad_toList l (by omega), openingOk, ← hl, List.drop_left]; simp

theorem openedKeys_pad (iv : BitVec 128) (δ : C.Chal) {l : List C.Key}
    (hl : l.length = (C.revealed δ).length) (h : (C.revealed δ).length ≤ C.P.Topen) :
    C.openedKeys iv δ (Vector.ofFn fun t : Fin C.P.Topen => l.getD t 0).toList =
      C.openedKeys iv δ l := by
  apply openedKeys_congr
  rw [← hl, pad_take l (by omega), List.take_length]

/-- An accepted opening is determined by its first `|revealed|` keys. -/
theorem openingOk_ext (δ : C.Chal) {n n' : List C.Key} (h : C.openingOk δ n = true)
    (h' : C.openingOk δ n' = true) (hl : n.length = n'.length)
    (ht : n.take (C.revealed δ).length = n'.take (C.revealed δ).length) : n = n' := by
  simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h h'
  rw [← List.take_append_drop (C.revealed δ).length n, ← List.take_append_drop (C.revealed δ).length n',
    ht, List.eq_replicate_iff.2 ⟨rfl, h.2⟩, List.eq_replicate_iff.2 ⟨rfl, h'.2⟩,
    List.length_drop, List.length_drop, hl]

end Ctx
end Faest
