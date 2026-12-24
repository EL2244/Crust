import Gyre.Async.Quantum.Proof.Hashed.OpensRoot
import Gyre.Async.Quantum.Proof.Hashed.Steps
open Gyre.Async.Digests Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Opening
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h : In (V L) → Ans L} {D D' : Finset (In (V L) × Ans L)}
  {z lf : Leaf ℕ (V L)} {j k : ℕ} {s : Sd L} {st : Step} {c : Ctx Fq (V L) ℕ}

theorem keeps_id : Keeps (id : Leaf ℕ (V L) → _) := ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem pair_position {i l : ℕ} (e : p.pair s i l) : 1 ≤ l ∧ l ≤ s.n := by
  obtain ⟨q, h1, -⟩ := (Option.any_eq_true _ _).1 (e l (by simp))
  simp only [Sid.party, Committee.party] at h1
  split_ifs at h1 with h0
  have := (List.getElem?_eq_some_iff.1 h1).1
  simp only [Sid.n, Committee.n]
  omega
theorem keeps_digest (p : Game.Setup L) : Keeps (Digests.digest p) where
  names lf := by unfold Digests.digest; split_ifs <;> simp
  frag lf xs := by
    by_cases k : Hidden p lf
    · rw [Digests.digest, Digests.digest, if_pos k, if_pos (show Hidden p { lf with frag := xs } from k)]
    · rw [Digests.digest, Digests.digest, if_neg k, if_neg (show ¬ Hidden p { lf with frag := xs } from k)]
  zero lf e := if_neg fun k => by have := pair_position k.1; omega
  high lf e := if_neg fun k => k.2.elim (by omega) fun k => by have := pair_position k; omega
theorem openRoot_inj (p : Game.Setup L) (hf : Tabled h D) : Function.Injective (openRoot D) := by
  simpa using inj_map p hf keeps_id fun _ _ _ _ _ _ _ _ e _ => e

theorem openVec_nil {d e} (f : find D d = some (.vec (s, st, j, k) e)) (n : e.1 ≠ []) : openVec D s st j k ([], d) = e := by
  simp only [openVec, f, if_true, true_and, if_pos n]
theorem openVec_cases (d : ℕ) : openVec D s st j k ([], d) = ([], d) ∨
    ∃ e, find D d = some (.vec (s, st, j, k) e) ∧ e.1 ≠ [] ∧ openVec D s st j k ([], d) = e := by
  by_cases f : ∃ e, find D d = some (.vec (s, st, j, k) e) ∧ e.1 ≠ []
  · obtain ⟨e, f, n⟩ := f
    exact .inr ⟨e, f, n, openVec_nil f n⟩
  · refine .inl ?_
    simp only [openVec, if_true]
    split
    · next y e' f' => exact if_neg fun ⟨h1, h2⟩ => f ⟨e', h1 ▸ f', h2⟩
    · rfl
theorem openVec_back (hf : Tabled h D) {d e} (f : find D d = some (.vec (s, st, j, k) e)) (n : e.1 ≠ []) :
    openVec D s st j k e = ([], d) := by
  obtain ⟨y, h1, rfl⟩ := find_mem f
  have k' : ∃ y : Ans L, (In.vec (s, st, j, k) e, y) ∈ D ∧ find D y.1 = some (.vec (s, st, j, k) e) := ⟨y, h1, f⟩
  rw [openVec, if_neg n, dif_pos k', show k'.choose = y from (hf _ k'.choose_spec.1).trans (hf _ h1).symm]
theorem openVec_other {e : List (V L) × ℕ} (n : e.1 ≠ []) (f : ∀ d, find D d ≠ some (.vec (s, st, j, k) e)) :
    openVec D s st j k e = e := by
  rw [openVec, if_neg n, dif_neg fun ⟨y, _, f'⟩ => f _ f']
theorem openVec_invol (hf : Tabled h D) (s st j k) : Function.Involutive (openVec D s st j k) := fun ⟨xs, d⟩ => by
  by_cases n : xs = []
  · subst n
    rcases openVec_cases (D := D) (s := s) (st := st) (j := j) (k := k) d with e | ⟨e, f, n, e'⟩
    · rw [e, e]
    · rw [e', openVec_back hf f n]
  · by_cases f : ∃ d', find D d' = some (.vec (s, st, j, k) (xs, d))
    · obtain ⟨d', f⟩ := f
      rw [openVec_back hf f n, openVec_nil f n]
    · rw [openVec_other n (not_exists.1 f), openVec_other n (not_exists.1 f)]

theorem whole_of_key {r lvs b i l a} (hl : l ≠ 0) (e : openRoot D r = lvs ++ [keyLeaf s b i l a]) :
    ∃ z, r = [z] ∧ Shaped z ∧ z.l ≤ 128 ∧ Whole D z ∧ z.sid = s ∧ z.b = b ∧ z.i = i ∧ z.l = l := by
  have m : mark (openRoot D r) = some (0, false) := by
    rw [e, mark_concat]; exact congrArg (fun x => some (0, x)) (decide_eq_false hl)
  rcases kind (D := D) r with ⟨rfl, h1⟩ | ⟨z, e1, h1⟩ | ⟨z, rfl, s1, l1, w1, h1⟩ | ⟨z, rfl, s1, l1, w1, n1, b1, h1, k1⟩ |
    ⟨z, rfl, s1, -, n1, b1, h1, k1⟩
  case inr.inr.inl =>
    rw [open_whole s1 l1 w1] at e
    have ek := List.singleton_inj.1 (List.append_inj' e (by simp only [List.length_singleton])).2
    obtain ⟨w, a⟩ := Option.isSome_iff_exists.1 w1.2.1
    rw [keySlot, a, Option.getD_some, (keyIn_iff.1 a).2] at ek
    simp only [keyLeaf, Leaf.mk.injEq] at ek
    exact ⟨z, rfl, s1, l1, w1, ek.1, ek.2.1, ek.2.2.1, ek.2.2.2.1⟩
  all_goals cases m.symm.trans h1
theorem sound (hf : Tabled h D) : Sound c (digs p h h) (opn D) where
  root r s i prev N l key item hl e := by
    change openRoot D r = _ at e
    obtain ⟨z, rfl, s1, l1, w1, a1, a2, a3, a4⟩ := whole_of_key (by have := member hl; omega) e
    rw [← e, open_whole s1 l1 w1, ← a1, ← a2, ← a3, ← a4]
    exact whole_root hf s1 w1
  vec s st j k d xs salt n e := by
    change openVec D s st j k ([], d) = _ at e
    rcases openVec_cases (D := D) (s := s) (st := st) (j := j) (k := k) d with e1 | ⟨e', f, -, e1⟩
    · exact absurd (congrArg Prod.fst (e.symm.trans e1)) n
    · rw [find_head hf f, vec_eq, ← e, e1]
theorem idx_lt (e : j ∈ s.members) : s.members.idxOf j < 2 ^ Plan.lg s.m :=
  (List.idxOf_lt_length_of_mem e).trans_le (Plan.le_two_pow_lg _)
theorem stubIn_stub (lf : Leaf ℕ (V L)) : stubIn (stub (digs p h h) lf) =
    .leaf { lf with frag := [] } (h (.list { lf with part := 0 })).1 := by
  simp only [stubIn, stub, Nat.unpair_pair, list_eq]
theorem sliceIn_of (hD : Apart D) (hs : lf.frag.length < 2 ^ 30) (e : (.list { lf with part := 0 }, h (.list { lf with part := 0 })) ∈ D) :
    sliceIn D { lf with frag := [] } (h (.list { lf with part := 0 })).1 = some lf.frag :=
  sliceIn_iff.2 ⟨_, find_eq hD e, rfl, hs, rfl⟩
theorem open_tree (hD : Apart D) {b i l a} (hn : s.n ≤ 128) (hl : l ∈ s.members) {F : ℕ → Leaf ℕ (V L)}
    (hF : ∀ j, (F j).sid = s ∧ (F j).b = b ∧ (F j).i = i ∧ (F j).l = l ∧ (F j).h = j)
    (hs : ∀ j ∈ s.members, (F j).frag.length < 2 ^ 30)
    (e : ∀ y ∈ rootPts p h s (s.members.map F ++ [keyLeaf s b i l a]), (y, h y) ∈ D) :
    ∃ z, rootOn (digs p h h) s b i l (s.members.map F ++ [keyLeaf s b i l a]) = [z] ∧ Whole D z ∧
      openRoot D [z] = s.members.map F ++ [keyLeaf s b i l a] := by
  simp only [rootPts, List.dropLast_concat, List.getLast?_concat, Option.toList_some, List.flatMap_singleton,
    List.mem_append] at e
  rw [rootOn, List.dropLast_concat, List.getLast?_concat, Option.elim_some, root]
  refine ⟨_, rfl, ?_⟩
  generalize hz : (⟨s, b, i, l, 130 + _, 0, []⟩ : Leaf ℕ (V L)) = z
  have m := member hl
  have sh : Shaped z := hz ▸ shaped_root hn hl (by omega)
  obtain ⟨z1, z2, z3, z4⟩ : z.sid = s ∧ z.b = b ∧ z.i = i ∧ z.l = l := hz ▸ ⟨rfl, rfl, rfl, rfl⟩
  have down := tree_below hD _ _ fun y hy => e y (.inl (.inr hy))
  have top : halves D z = some (tree (digs p h h) (Plan.lg s.m) ((s.members.map F).map (leafDig (digs p h h))),
      (digs p h h).leaf (keyLeaf s b i l a) 0) := by
    rw [halves, ← hz]
    dsimp only
    rw [Nat.add_sub_cancel_left, node_eq, find_eq hD (e _ (.inr (.tail _ (.head _))))]
    rfl
  have pts : ∀ j ∈ s.members, ∀ y ∈ leafPts p h (F j), (y, h y) ∈ D := fun j hj y hy =>
    e y (.inl (.inl (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hj, hy⟩)))
  have one : ∀ j ∈ s.members, leafIn D z j = some ({ F j with frag := [] }, ((h (.list { F j with part := 0 })).1 : ℕ)) := fun j hj => by
    obtain ⟨f1, f2, f3, f4, f5⟩ := hF j
    refine leafIn_iff.2 ⟨⟨_, _, _, top, ?_, find_eq hD (stubIn_stub (p := p) (F j) ▸ pts j hj _ (.tail _ (.head _)))⟩,
      by rw [z1, z2, z3, z4, ← f1, ← f2, ← f3, ← f4]; exact congrArg (fun n => ({ F j with h := n, frag := [] } : Leaf ℕ (V L))) f5⟩
    rw [z1, down _ (idx_lt hj), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_idxOf hj,
      Option.map_some, Option.map_some, Option.getD_some, leafDig_eq]
  have cut : ∀ j ∈ s.members, sliceIn D { F j with frag := [] } (h (.list { F j with part := 0 })).1 = some (F j).frag :=
    fun j hj => sliceIn_of hD (hs j hj) (pts j hj _ (.head _))
  have key : keyIn D z = some (keyLeaf s b i l a) :=
    keyIn_iff.2 ⟨⟨_, _, top, by rw [leaf_eq]; exact find_eq hD (e _ (.inr (.head _)))⟩, by rw [z1, z2, z3, z4]; rfl⟩
  have w : Whole D z := ⟨fun j hj => ⟨_, one j (z1 ▸ hj), by rw [cut j (z1 ▸ hj)]; rfl⟩, by rw [key]; rfl, _, top,
    fun n h1 h2 => by
      rw [z1] at h1 h2 ⊢
      rw [down n h1, List.getD_eq_default _ _ (by rw [List.length_map, List.length_map]; exact h2)]⟩
  refine ⟨w, ?_⟩
  rw [open_whole sh (by omega) w, keySlot, key, z1, Option.getD_some]
  exact congrArg (· ++ _) (List.map_congr_left fun j hj => by rw [slot, one j hj, Option.elim_some, filled, cut j hj]; rfl)
theorem empties_name {b i d} (E : List ℕ) : empties (⟨s, b, i, 129 + Encodable.encode E, d, 0, []⟩ : Leaf ℕ (V L)) = E := by
  simp only [empties, Nat.add_sub_cancel_left, Denumerable.ofNat_encode]
theorem open_sums (hD : Apart D) {W i prev N keys sh} (hn : s.n ≤ 128) (hi : i ∈ s.members)
    (e : ∀ y ∈ sumPts p h s (totals c W s i prev N keys sh), (y, h y) ∈ D) :
    openRoot D (root s (prev.length + 1) i (sumName c s i prev N) (tree (digs p h h) (Plan.lg s.m)
      (totalDigs (digs p h h) (totals c W s i prev N keys sh)))) = totals c W s i prev N keys sh := by
  simp only [sumPts, List.mem_append] at e
  have down := tree_below hD _ _ fun y hy => e y (.inr hy)
  rw [root]
  generalize hz : (⟨s, prev.length + 1, i, _, 130 + _, 0, []⟩ : Leaf ℕ (V L)) = z
  have sh' : Shaped z := hz ▸ shaped_root hn hi (by unfold sumName; omega)
  obtain ⟨z1, z2, z3⟩ : z.sid = s ∧ z.b = prev.length + 1 ∧ z.i = i := hz ▸ ⟨rfl, rfl, rfl⟩
  have z4 : ¬ z.l ≤ 128 := by rw [← hz]; unfold sumName; dsimp only; omega
  have z5 : z.h - 130 = tree (digs p h h) (Plan.lg s.m) (totalDigs (digs p h h) (totals c W s i prev N keys sh)) :=
    by rw [← hz]; dsimp only; rw [Nat.add_sub_cancel_left]
  have z6 : empties z = s.members.filter fun l => decide (l ≠ i ∧ c.itemVals s i prev N l = []) := by
    rw [← hz, sumName, empties_name]
  have mem : ∀ j ∈ s.members, (j = i ∨ j ∈ empties z) ↔ (j = i ∨ c.itemVals s i prev N j = []) := fun j hj => by
    simp only [z6, List.mem_filter, hj, true_and, decide_eq_true_eq]
    exact or_congr_right' fun n => and_iff_right n
  obtain ⟨G, hG⟩ : ∃ G : ℕ → List (V L), totals c W s i prev N keys sh = s.members.map fun l =>
    if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else totLeaf s (prev.length + 1) i l (G l) :=
    ⟨_, rfl⟩
  have one : ∀ j ∈ s.members, sumIn D z j = some (if j = i ∨ c.itemVals s i prev N j = [] then
      totLeaf s (prev.length + 1) i 0 [] else totLeaf s (prev.length + 1) i j (G j)) := fun j hj => by
    refine sumIn_iff.2 ⟨_, by rw [z1, z5]; exact down _ (idx_lt hj), ?_⟩
    have m := member hj
    rw [z1, z2, z3, hG, totalDigs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_idxOf hj,
      Option.map_some, Option.map_some, Option.getD_some]
    by_cases k : j = i ∨ c.itemVals s i prev N j = []
    · rw [if_pos ((mem j hj).2 k), if_pos k]
      exact ⟨if_pos rfl, rfl⟩
    · rw [if_neg (mt (mem j hj).1 k), if_neg k, if_neg (show ¬ (totLeaf s (prev.length + 1) i j (G j)).l = 0 from (by omega : ¬ j = 0)), list_eq]
      refine ⟨find_eq hD (e _ (.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨?_, decide_eq_true (show j ≠ 0 by omega)⟩)))), rfl⟩
      rw [hG]
      exact List.mem_map.2 ⟨j, hj, if_neg k⟩
  have w : WholeT D z := ⟨fun j hj => by rw [one j (z1 ▸ hj)]; rfl, fun n h1 h2 => by
      rw [z1] at h1 h2 ⊢
      rw [z5, down n h1, List.getD_eq_default _ _ (by rw [totalDigs, hG, List.length_map, List.length_map]; exact h2)], by
    rw [z1, z3]
    refine z6.trans (List.filter_congr fun j hj => decide_eq_decide.2 (and_congr_right fun n => ?_))
    exact (or_iff_right n).symm.trans ((mem j hj).symm.trans (or_iff_right n))⟩
  rw [open_wholeT sh' z4 w, z1, hG]
  exact List.map_congr_left fun j hj => by rw [sumSlot, one j hj]; rfl
theorem rootOf_opn (Hd : Header ℕ (V L)) (l : ℕ) : rootOf ((opn D).hd Hd) l = openRoot D (rootOf Hd l) := by
  simp only [rootOf, Opn.hd, opn, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Hd.roots[l - 1]? <;> rfl
theorem climb_concat : ∀ (ws : List ℕ) (v n k), n < 2 ^ ws.length →
    climb (digs p h h) v n (ws ++ [k]) = (h (.node (climb (digs p h h) v n ws) k)).1 ∧
      pathPts h v n (ws ++ [k]) = pathPts h v n ws ++ [.node (climb (digs p h h) v n ws) k]
  | [], v, n, k, hn => by
    obtain rfl : n = 0 := by simpa using hn
    exact ⟨rfl, rfl⟩
  | w :: ws, v, n, k, hn => by
    rw [List.length_cons, pow_succ] at hn
    simp only [List.cons_append, climb, pathPts, node_eq]
    split_ifs <;> exact ⟨(climb_concat ws _ _ k (by omega)).1, congrArg _ (climb_concat ws _ _ k (by omega)).2⟩
theorem open_path (hD : Apart D) {way i Hd l} (hn : s.n ≤ 128) (v : leads (digs p h h) way s i Hd l z)
    (e : (stubIn z, h (stubIn z)) ∈ D) (e' : ∀ y ∈ pathPts h (h (stubIn z)).1 (s.members.idxOf z.h) (way.leaf l z.h), (y, h y) ∈ D) :
    ∃ r t k, rootOf Hd l = [r] ∧ Shaped r ∧ r.sid = s ∧ r.b = Hd.b ∧ r.i = i ∧ r.l = l ∧ halves D r = some (t, k) ∧
      (way.leaf l z.h).getLast? = some k ∧ leafIn D r z.h = some ({ z with b := z.b.unpair.1 }, z.b.unpair.2) := by
  simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at v
  obtain ⟨⟨⟨hl, -, hh⟩, n1, n2, n3, n4, n5⟩, len, rt⟩ := v
  obtain ⟨ws, k, ew⟩ := (List.eq_nil_or_concat' (way.leaf l z.h)).resolve_left fun k => by simp [k] at len
  rw [ew, List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at len
  have lt : s.members.idxOf z.h < 2 ^ ws.length := len ▸ idx_lt hh
  obtain ⟨c1, c2⟩ := climb_concat (p := p) (h := h) ws (h (stubIn z)).1 _ k lt
  rw [ew, stubDig, leaf_eq] at rt
  rw [ew, c2] at e'
  have m := member hl
  have top : halves D ⟨s, Hd.b, i, l, 130 + climb (digs p h h) (h (stubIn z)).1 (s.members.idxOf z.h) (ws ++ [k]), 0, []⟩ =
      some (climb (digs p h h) (h (stubIn z)).1 (s.members.idxOf z.h) ws, k) := by
    rw [halves]
    dsimp only
    rw [Nat.add_sub_cancel_left, c1, find_eq hD (e' _ (List.mem_append_right _ (.head _)))]
    rfl
  refine ⟨_, _, k, rt, shaped_root hn hl (by omega), rfl, rfl, rfl, rfl, top, by rw [ew, List.getLast?_concat],
    leafIn_iff.2 ⟨⟨_, _, _, top, ?_, find_eq hD e⟩, by rw [← n1, ← n2, ← n3, ← n4, ← n5]⟩⟩
  have := climb_below (p := p) hD ws _ _ (fun y hy => e' y (List.mem_append_left _ hy)) lt
  rwa [len] at this
theorem open_stub (hf : Tabled h D) (hD : Apart D) {way i Hd l} (hn : s.n ≤ 128) (v : leads (digs p h h) way s i Hd l z)
    (e : (stubIn z, h (stubIn z)) ∈ D) (e' : ∀ y ∈ pathPts h (h (stubIn z)).1 (s.members.idxOf z.h) (way.leaf l z.h), (y, h y) ∈ D) :
    leafAt s ((opn D).hd Hd) l z.h = some (openStub D z) ∧ ∀ k, let w := keyLeaf s Hd.b i l k
      (.leaf w 0, h (.leaf w 0)) ∈ D → ((way.leaf l z.h).getLast? = some ((digs p h h).leaf w 0) ↔
        (rootOf ((opn D).hd Hd) l)[s.m]? = some w) := by
  obtain ⟨r, t, k, rt, sh, r1, r2, r3, r4, top, last, one⟩ := open_path hD hn v e e'
  simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at v
  obtain ⟨⟨⟨hl, -, hh⟩, -, -, -, -, n5⟩, -⟩ := v
  have m := member hl
  have o := open_position (D := D) sh (by omega)
  rw [r1] at o
  refine ⟨?_, fun a => ?_⟩
  · rw [leafAt, if_pos hh, rootOf_opn, rt, o, List.getElem?_append_left (by
      rw [List.length_map]; exact List.idxOf_lt_length_of_mem hh), List.getElem?_map, List.getElem?_idxOf hh, Option.map_some,
      slot, one, Option.elim_some, openStub, if_pos n5]
  · intro w hw
    rw [rootOf_opn, rt, o, List.getElem?_append_right (by rw [List.length_map]; exact le_rfl), List.length_map, Sid.m,
      Nat.sub_self, List.getElem?_cons_zero, last, leaf_eq, Option.some.injEq, Option.some.injEq]
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [keySlot, keyIn_iff.2 ⟨⟨t, k, top, x ▸ find_eq hD hw⟩, by rw [r1, r2, r3, r4]; rfl⟩]
      rfl
    · cases y : keyIn D r with
      | none =>
        rw [keySlot, y] at x
        exact absurd (congrArg Leaf.l x) (show ¬ 0 = l by omega)
      | some w' =>
        rw [keySlot, y, Option.getD_some] at x
        obtain ⟨⟨t', k', a1, a2⟩, -⟩ := keyIn_iff.1 y
        cases top.symm.trans a1
        exact x ▸ find_head hf a2
theorem open_leaf (hD : Apart D) (hs : lf.frag.length < 2 ^ 30) (e : ∀ y ∈ leafPts p h lf, (y, h y) ∈ D) :
    openStub D (stub (digs p h h) lf) = lf := by
  have k := sliceIn_of hD hs (e _ (.head _))
  rw [openStub, if_pos (show (stub (digs p h h) lf).frag = [] from rfl)]
  simp only [stub, Nat.unpair_pair, list_eq, filled, k, Option.getD_some]
theorem open_total_at (hD : Apart D) {way i Hd l} (hn : s.n ≤ 128) (hl : l ∈ s.members) (hi : l ≠ i)
    (v : rooted (digs p h h) c way s i Hd l) (e : (.list (totLeaf s Hd.b i l (way.total l)),
      h (.list (totLeaf s Hd.b i l (way.total l)))) ∈ D)
    (e' : ∀ y ∈ pathPts h (h (.list (totLeaf s Hd.b i l (way.total l)))).1 (s.members.idxOf l) (way.path l), (y, h y) ∈ D) :
    c.totalAt s i ((opn D).hd Hd) l = some (way.total l) := by
  unfold rooted at v
  change (if c.itemVals s i Hd.prev Hd.N l = [] then _ else
    ((((Hd.roots.map (openRoot D)).getD s.n [])[s.members.idxOf l]?).filter fun lf =>
      decide (lf = totLeaf s Hd.b i l lf.frag ∧ lf.frag.length = s.f + 1)).map (·.frag)) = _
  split_ifs at v ⊢ with k
  · rw [of_decide_eq_true v]
  obtain ⟨v1, v2, v3⟩ := of_decide_eq_true v
  have o : (Hd.roots.map (openRoot D)).getD s.n [] = openRoot D (Hd.roots.getD s.n []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Hd.roots[s.n]? <;> rfl
  have down := climb_below (p := p) hD _ _ _ e' (v2 ▸ idx_lt hl)
  rw [o, v3, root, open_total (shaped_root hn hl (by unfold sumName; omega)) (by unfold sumName; dsimp only; omega),
    List.getElem?_append_left (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem hl), List.getElem?_map,
    List.getElem?_idxOf hl, Option.map_some, sumSlot, sumIn_iff.2 ⟨_, by rw [Nat.add_sub_cancel_left, ← v2]; exact down, by
      rw [if_neg]
      · exact ⟨find_eq hD e, rfl⟩
      · rw [sumName, empties_name]
        exact fun x => x.elim hi fun x => k (of_decide_eq_true (List.mem_filter.1 x).2).2⟩,
    Option.getD_some, Option.filter_some, if_pos (decide_eq_true ⟨rfl, v1⟩)]
  rfl

abbrev Single (p : Game.Setup L) (D : Finset (In (V L) × Ans L)) : Prop := One (Digests.digest p) D
theorem cls_moved (hf : Tabled h D) (one : Single p D) {g : Leaf ℕ (V L) → Leaf ℕ (V L)}
    (hg : ∀ lf, Digests.digest p (g lf) = Digests.digest p lf) (r) : (cls p D).G (((opn D).G r).map g) = r := by
  simp only [cls, opn, List.map_map, Function.comp_def, hg]
  exact Function.leftInverse_invFun (inj_map p hf (keeps_digest p) one) r
theorem cls_root (hf : Tabled h D) (one : Single p D) (r) : (cls p D).G ((opn D).G r) = r := by
  simpa using cls_moved hf one (g := id) (fun _ => rfl) r
theorem cls_digest {g : Leaf ℕ (V L) → Leaf ℕ (V L)} (hg : ∀ lf, Digests.digest p (g lf) = Digests.digest p lf) (r) :
    (cls p D).G (r.map g) = (cls p D).G r := by
  simp only [cls, List.map_map, Function.comp_def, hg]
theorem cls_vec (hf : Tabled h D) (s st j k e) : (cls p D).V s st j k ((opn D).V s st j k e) = e :=
  Function.leftInverse_invFun (openVec_invol hf s st j k).injective e
theorem cls_vec_eq (hf : Tabled h D) (s st j k) : (cls p D).V s st j k = openVec D s st j k := funext fun e => by
  rw [← cls_vec (p := p) hf s st j k (openVec D s st j k e)]
  exact congrArg _ (openVec_invol hf s st j k e).symm
end Gyre.Async.Hashed.Opening
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async.Hashed.Opening
theorem opens {L : Type} [Field L] [Algebra Fq L] : Opens L := fun p c _ _ hf =>
  ⟨⟨openRoot_inj p hf, openVec_invol hf, openStub_inj hf, sound hf, inj_map p hf (keeps_digest p)⟩, fun hD =>
    ⟨fun s i prev N l key item hn hl hc e => by
      obtain ⟨z, a, -, b⟩ := open_tree (F := c.mkLeaf s i prev N l key item) hD hn hl (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (fun j _ => (Slices.slice_length ..).trans_lt hc) e
      exact (congrArg _ a).trans b,
      fun _ _ _ _ _ _ _ hn hi e => open_sums hD hn hi e, fun _ _ _ _ _ _ hn v e e' => open_stub hf hD hn v e e',
      fun _ hs e => open_leaf hD hs e, fun _ _ _ _ _ hn hl hi v e e' => open_total_at hD hn hl hi v e e',
      fun _ _ _ _ _ n e => by
        rw [vec_eq]
        exact openVec_nil (find_eq hD e) n⟩⟩
end Gyre.Async.Hashed
