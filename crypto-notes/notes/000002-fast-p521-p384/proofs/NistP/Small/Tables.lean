import NistP.Small.Main
/-! # From what a writer shows to the tables that later calls are given -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
variable {C : Curve} {K : Consts} {R : C.S} {ι : ℕ → List ℕ}

/-- The inputs from a on are the halves of the tables and the start of P's public comb. -/
def HasPublic (C : Curve) (K : Consts) (ι : ℕ → List ℕ) (a : ℕ) (P : C.Point) : Prop :=
  ∃ t, Begun 1 (K.shape 0) P t ∧ Describes ((K.shape 0).count + 1) (fun h => ι (h + (a - 100))) t

omit rt in
theorem listed_getD : ∀ (l : List (C.F × C.F)) (tail) (i : ℕ) (h : i < l.length),
    (listed l ++ tail).getD (2 * i) [0] = [l[i].1.val] ∧ (listed l ++ tail).getD (2 * i + 1) [0] = [l[i].2.val]
  | _ :: _, _, 0, _ => ⟨rfl, rfl⟩
  | _ :: l, t, i + 1, h => by simpa [listed, Nat.mul_succ] using listed_getD l t i (by simpa using h)
omit rt in
theorem listed_at : ∀ (l tail : List (C.F × C.F)) (i : ℕ) (h : i < l.length),
    (listed (l ++ tail))[2 * i]? = some [l[i].1.val] ∧ (listed (l ++ tail))[2 * i + 1]? = some [l[i].2.val]
  | _ :: _, _, 0, _ => ⟨rfl, rfl⟩
  | _ :: l, t, i + 1, h => by simpa [listed, Nat.mul_succ] using listed_at l t i (by simpa using h)
omit rt in
theorem length_listed (l : List (C.F × C.F)) : (listed l).length = 2 * l.length := by induction l <;> simp_all [listed]; omega

omit rt in
theorem mem_places {s : Shape} {once} (w : Writable s once) {m e} (hm : m < s.count) (he : e < 2 ^ (s.first (m + 1) - s.first m - 1)) : (m, e) ∈ places s once := by
  cases once <;> simp only [Writable, places, Bool.false_eq_true, if_false, if_true] at w ⊢
  · exact List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, List.mem_append_left _ (List.mem_map_of_mem ((w m hm).2.2 e he))⟩
  · obtain rfl : m = 0 := by omega
    simp only [Shape.first, w.1, w.2] at he
    exact List.mem_map_of_mem ((by decide +kernel : ∀ e < 32, e ∈ sixPlaces) e he)

/-- Half h of table m, taken from the values r that the writer of comb i shows; table count has the start alone. -/
def halfOf (s : Shape) (once : Bool) (r : List (List ℕ)) (m h : ℕ) : List ℕ :=
  (List.range (if m = s.count then 1 else 2 ^ (s.first (m + 1) - s.first m - 1))).map fun e =>
    (r.getD (1 + (2 * (places s once ++ [(s.count, 0)]).idxOf (m, e) + h)) []).headD 0

theorem Spread.tables (k : K.Of C R) {F i} (hi : i < 4) (w : Writable (K.shape i) (i == 2)) {P : C.Point} {r} (h : Spread C K F i P r) :
    ∃ Z t, Z ≠ 0 ∧ Begun Z (K.shape i) P t ∧ (if i = 2 then r.getD (r.length - 2) [] = [(Z ^ 2).val] ∧ r.getD (r.length - 1) [] = [(Z ^ 3).val] else Z = F) ∧
      ∀ m < (K.shape i).count + (K.shape i).starts, halfOf (K.shape i) (i == 2) r m 0 = (t.getD m []).map (·.1.val) ∧ halfOf (K.shape i) (i == 2) r m 1 = (t.getD m []).map (·.2.val) := by
  obtain ⟨Z, _, z0, z1, ⟨l, hl, rfl⟩, rfl⟩ := h
  have pos : 0 < (K.shape i).count := (k.room i hi).count.1
  have j2 : i = 2 → (K.shape i).join = 0 := fun c => c ▸ k.joins.2
  generalize K.shape i = s at *
  have st : s.starts = if s.join = 0 then 1 else 0 := rfl
  let n (m : ℕ) := if m = s.count then 1 else 2 ^ (s.first (m + 1) - s.first m - 1)
  let at' (m e : ℕ) := (places s (i == 2) ++ [(s.count, 0)]).idxOf (m, e)
  have key (m) (hm : m < s.count + s.starts) (e) (he : e < n m) : ∃ h : at' m e < l.length, Over Z (entryOf s P (m, e)) l[at' m e] := by
    have mem : (m, e) ∈ places s (i == 2) ++ if i == 2 then [(s.count, 0)] else [] := by
      by_cases c : m = s.count
      · obtain rfl : e = 0 := by simpa [n, c] using he
        cases i == 2 <;> simp [c, places, Shape.places]
        exact ⟨0, pos, .inr ⟨rfl, by split at st <;> omega⟩⟩
      · exact List.mem_append_left _ (mem_places w (by split at st <;> omega) (by simpa [n, c] using he))
    have e' : at' m e = (places s (i == 2) ++ if i == 2 then [(s.count, 0)] else []).idxOf (m, e) := by
      revert mem; simp only [at']; cases i == 2 <;> simp +contextual [List.idxOf_append_of_mem]
    have lt := List.idxOf_lt_length_of_mem mem
    have b := hl.get lt (hl.length_eq ▸ lt)
    simp only [List.get_eq_getElem, List.getElem_idxOf] at b
    simp only [e']
    exact ⟨hl.length_eq ▸ lt, b⟩
  obtain ⟨x, y, two⟩ := exists_isAff (P := 2 • P) fun e => by      -- a comb without a start has one all the same
    obtain ⟨_, _, _, a, -⟩ := key 0 (by omega) 0 (by simp only [n]; split <;> positivity)
    have hP : P ≠ 0 := fun c => a.ne_zero (by simp [entryOf, c, tableF])
    rw [← natCast_zsmul, C.zsmul_eq_zero_iff hP] at e
    have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 e); have := C.three_lt_n; omega
  let t := (List.range (s.count + s.starts)).map (fun m => (List.range (n m)).map fun e => l.getD (at' m e) (0, 0)) ++ [[(x * Z ^ 2, 2 * y * Z ^ 3)]]
  have tm (m) (hm : m < s.count + s.starts) : t.getD m [] = (List.range (n m)).map fun e => l.getD (at' m e) (0, 0) := by
    simp only [t, List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (show m < (List.map _ (List.range _)).length by simpa using hm), List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some]
  have all (m) (hm : m < s.count + s.starts) : Holds Z (fun e => entryOf s P (m, e)) (n m) (t.getD m []) := by
    rw [tm m hm]
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨a, b⟩ := key m hm e (by simpa using he)
    simpa [a] using b
  refine ⟨Z, t, z0, ⟨fun m hm => by simpa [n, entryOf, hm.ne] using all m (by omega), ?_⟩, ?_, fun m hm => ?_⟩
  · by_cases j : s.join = 0
    · simpa [n, entryOf] using all s.count (by rw [st, if_pos j]; omega)
    · rw [List.getD_append_right _ _ _ _ (by simp [st, j])]; simpa [st, j] using holds_one.2 ⟨x, y, two, rfl⟩
  · split <;> rename_i c
    · simp [c, listed]
    · exact z1 c
  · simp only [halfOf, tm m hm, List.map_map]
    constructor <;> refine List.map_congr_left fun e he => ?_ <;> obtain ⟨q, -⟩ := key m hm e (List.mem_range.1 he) <;>
      have := listed_at l (if i == 2 then [(Z ^ 2, Z ^ 3)] else []) _ q <;>
      rw [add_comm 1, List.getD_cons_succ, List.getD_eq_getElem?_getD]
    · rw [this.1]; simp [q]
    · rw [this.2]; simp [q]

/-- STATUS: inputs that list the halves describe the secret comb (i = 1), or that of a peer, with its random scale (i = 3). -/
theorem Spread.comb (k : K.Of C R) {i} (hi : i ∈ [1, 3]) (w : Writable (K.shape i) false) {F} {P : C.Point} {r} (h : Spread C K F i P r)
    (e : ∀ m ≤ (K.shape i).count, ι (100 + 2 * m) = halfOf (K.shape i) false r m 0 ∧ ι (101 + 2 * m) = halfOf (K.shape i) false r m 1) (z : if i = 3 then ι 12 = [F.val] else F = 1) :
    HasComb K i ι P := by
  have n2 : i ≠ 2 := by simp at hi; omega
  have b : (i == 2) = false := by simpa using n2
  obtain ⟨Z, t, a, b, c, d⟩ := h.tables k (by simp at hi; omega) (b ▸ w)
  rw [if_neg n2] at c; subst c
  simp only [show (i == 2) = false by simpa using n2] at d
  exact ⟨Z, t, a, b, by rw [if_neg n2]; exact ⟨fun m hm => have le : m ≤ (K.shape i).count := by unfold Shape.starts at hm; split at hm <;> omega
    ⟨(e m le).1.trans (d m hm).1, (e m le).2.trans (d m hm).2⟩, z⟩⟩

/-- STATUS: inputs that list the halves, the start and the scale describe the comb of a point seen once. -/
theorem Written.once (k : K.Of C R) (w : Writable (K.shape 2) true) {P : C.Point} {r} (h : Written C K 2 P r)
    (e : ι 100 = halfOf (K.shape 2) true r 0 0 ∧ ι 101 = halfOf (K.shape 2) true r 0 1) (z : [ι 26, ι 27, ι 24, ι 25] = r.drop 65) : HasComb K 2 ι P := by
  obtain ⟨Z, t, a, b, c, d⟩ := Spread.tables k (by decide) w h
  obtain ⟨Y, _, -, -, ⟨l, hl, rfl⟩, rfl⟩ := h
  have one := k.both.2.1
  have st : (K.shape 2).starts = 1 := if_pos k.joins.2
  have six : sixPlaces.length = 32 := by decide +kernel
  have len : l.length = 33 := by simpa [places, six] using hl.length_eq.symm
  have g (j) (hj : j < 4) := congrArg (·.getD j []) z
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at g
  simp only [if_true, List.length_cons, length_listed, List.length_append, len, List.getD_eq_getElem?_getD, beq_self_eq_true] at c g
  have s := d 1 (by omega)
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 b.2.1
  have ix : (places (K.shape 2) true ++ [(1, 0)]).idxOf (1, 0) = 32 := by rw [List.idxOf_append_of_notMem (by simp [places])]; simp [places, six]
  simp only [halfOf, one, if_true, beq_self_eq_true, List.range_one, List.map_cons, List.map_nil, ix, one ▸ eq] at s
  have u := listed_at l [(Y ^ 2, Y ^ 3)] 32 (by omega)
  simp only [add_comm 1, List.getD_cons_succ, List.getD_eq_getElem?_getD, add_zero, List.getElem?_cons_succ, u, Option.getD_some, List.headD_cons] at s
  refine ⟨Z, t, a, b, (if_pos rfl).mpr ⟨fun m hm => ?_, ⟨(g 2 (by decide)).trans c.1, (g 3 (by decide)).trans c.2⟩, ?_⟩⟩
  · obtain rfl : m = 0 := by omega
    exact ⟨e.1.trans (d 0 (by omega)).1, e.2.trans (d 0 (by omega)).2⟩
  · rw [startOf, eq]
    exact ⟨(g 0 (by decide)).trans ((congrArg (·.getD []) u.1).trans s.1), (g 1 (by decide)).trans ((congrArg (·.getD []) u.2).trans s.2)⟩

/-- STATUS: inputs that list the halves from input a on describe the public comb. -/
theorem Written.public (k : K.Of C R) (w : Writable (K.shape 0) false) {P : C.Point} {r} (h : Written C K 0 P r) {a} (ha : 100 ≤ a)
    (e : ∀ m ≤ (K.shape 0).count, ι (a + 2 * m) = halfOf (K.shape 0) false r m 0 ∧ ι (a + 2 * m + 1) = halfOf (K.shape 0) false r m 1) : HasPublic C K ι a P := by
  obtain ⟨Z, t, -, b, c, d⟩ := Spread.tables k (by decide) w h
  obtain rfl : Z = 1 := c
  have st : (K.shape 0).starts = 1 := if_pos k.joins.1
  exact ⟨t, b, fun m hm => ⟨by rw [← (d m (by omega)).1]; exact (congrArg ι (by omega)).trans (e m (by omega)).1, by rw [← (d m (by omega)).2]; exact (congrArg ι (by omega)).trans (e m (by omega)).2⟩⟩

omit rt in
/-- STATUS: words that hold the halves in a format meet the givens of a call, for inputs that list the halves. -/
theorem tablesGiven_holds {X : Format C.p} {D : Dump} {pos} {c : Comb} {x} (h : ∀ m < c.at'.length - 1, ∀ j < 2,
    let size := (c.at'.getD (m + 1) 0 - c.at'.getD m 0) / 2 / D.form.limbs
    X.has size (words x (D.form.half (pos + c.at'.getD m 0) size j)) (ι (100 + 2 * m + j))) : ∀ g ∈ D.tablesGiven pos c, g.Holds X ι x := by
  simp only [Dump.tablesGiven, List.forall_mem_flatMap, List.mem_range, List.forall_mem_map]
  exact fun m hm j hj => h m hm j (by simp at hj; omega)

end NistP.Small
