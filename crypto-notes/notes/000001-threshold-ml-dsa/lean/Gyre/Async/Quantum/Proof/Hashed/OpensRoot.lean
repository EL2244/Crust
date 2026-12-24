import Gyre.Async.Quantum.Proof.Hashed.OpensBase
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Opening
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h : In (V L) → Ans L} {D D' : Finset (In (V L) × Ans L)}
  {z lf : Leaf ℕ (V L)} {j : ℕ}

def Shaped (z : Leaf ℕ (V L)) : Prop :=
  130 ≤ z.h ∧ z.part = 0 ∧ z.frag = [] ∧ z.sid.n ≤ 128 ∧ z.sid.members ≠ [] ∧ z.l ≠ 0
def Whole (D : Finset (In (V L) × Ans L)) (z : Leaf ℕ (V L)) : Prop :=
  (∀ j ∈ z.sid.members, ∃ y ∈ leafIn D z j, (sliceIn D y.1 y.2).isSome) ∧ (keyIn D z).isSome ∧
    ∃ y ∈ halves D z, Fills D z.sid y.1
def WholeT (D : Finset (In (V L) × Ans L)) (z : Leaf ℕ (V L)) : Prop :=
  (∀ j ∈ z.sid.members, (sumIn D z j).isSome) ∧ Fills D z.sid (z.h - 130) ∧
    empties z = z.sid.members.filter fun j => decide (j ≠ z.i ∧ j ∈ empties z)
def slot (D : Finset (In (V L) × Ans L)) (z : Leaf ℕ (V L)) (j : ℕ) : Leaf ℕ (V L) :=
  (leafIn D z j).elim { z with l := 0, h := j } fun y => filled D y.1 y.2
def keySlot (D : Finset (In (V L) × Ans L)) (z : Leaf ℕ (V L)) : Leaf ℕ (V L) := (keyIn D z).getD { z with l := 0, h := 0 }
def sumSlot (D : Finset (In (V L) × Ans L)) (z : Leaf ℕ (V L)) (j : ℕ) : Leaf ℕ (V L) := (sumIn D z j).getD { z with l := 0, h := j }
def junk (lf : Leaf ℕ (V L)) : Leaf ℕ (V L) := { lf with l := 0, h := Nat.pair lf.l lf.h }
theorem member {s : Sd L} (e : j ∈ s.members) : 1 ≤ j ∧ j ≤ s.n := by
  have := List.mem_range'_1.1 (List.mem_filter.1 e).1
  omega
theorem nodup (s : Sd L) : s.members.Nodup := (List.nodup_range' ..).filter _
theorem shaped_root {s : Sd L} {b i l d : ℕ} (hn : s.n ≤ 128) (hj : j ∈ s.members) (hl : l ≠ 0) :
    Shaped (⟨s, b, i, l, 130 + d, 0, []⟩ : Leaf ℕ (V L)) :=
  ⟨Nat.le_add_right .., rfl, rfl, hn, List.ne_nil_of_mem hj, hl⟩
theorem open_position (e : Shaped z) (hz : z.l ≤ 128) :
    openRoot D [z] = z.sid.members.map (slot D z) ++ keySlot D z :: if Whole D z then [] else [z] := by
  rw [openRoot, if_pos ⟨rfl, e⟩, if_pos hz]
  exact congrArg _ (congrArg _ (if_congr Iff.rfl rfl rfl))
theorem open_total (e : Shaped z) (hz : ¬ z.l ≤ 128) :
    openRoot D [z] = z.sid.members.map (sumSlot D z) ++ if WholeT D z then [] else [z] := by
  rw [openRoot, if_pos ⟨rfl, e⟩, if_neg hz]
  exact congrArg _ (if_congr Iff.rfl rfl rfl)
theorem open_raw {r} (e : ¬ (r = [] ∧ Shaped z)) : openRoot D (z :: r) = (z :: r).map junk ++ [{ z with l := 0, h := 0 }] := by
  rw [openRoot]
  exact if_neg e

theorem leafIn_iff {y : Leaf ℕ (V L) × ℕ} : leafIn D z j = some y ↔ (∃ t k a, halves D z = some (t, k) ∧
    below D (Plan.lg z.sid.m) t (z.sid.members.idxOf j) = some a ∧ find D a = some (.leaf y.1 y.2)) ∧
    y.1 = ⟨z.sid, z.b, z.i, z.l, j, y.1.part, []⟩ := by
  obtain ⟨w, d⟩ := y
  simp only [leafIn, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, ⟨a, ⟨⟨t, k⟩, h1, h2⟩, h3⟩, h4⟩
    cases x with
    | leaf w' d' =>
      obtain ⟨h5, h6⟩ := Option.ite_none_right_eq_some.1 h4
      cases h6
      exact ⟨⟨t, k, a, h1, h2, h3⟩, h5⟩
    | _ => cases h4
  · rintro ⟨⟨t, k, a, h1, h2, h3⟩, h4⟩
    exact ⟨_, ⟨a, ⟨(t, k), h1, h2⟩, h3⟩, if_pos h4⟩
theorem leafIn_frag {y : Leaf ℕ (V L) × ℕ} (e : leafIn D z j = some y) : y.1.frag = [] := by
  rw [(leafIn_iff.1 e).2]
theorem keyIn_iff : keyIn D z = some lf ↔ (∃ t k, halves D z = some (t, k) ∧ find D k = some (.leaf lf 0)) ∧
    lf = keyLeaf z.sid z.b z.i z.l lf.part := by
  simp only [keyIn, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, ⟨⟨t, k⟩, h1, h3⟩, h4⟩
    cases x with
    | leaf w d =>
      obtain ⟨⟨h5, rfl⟩, h6⟩ := Option.ite_none_right_eq_some.1 h4
      cases h6
      exact ⟨⟨t, k, h1, h3⟩, h5⟩
    | _ => cases h4
  · rintro ⟨⟨t, k, h1, h2⟩, h3⟩
    exact ⟨_, ⟨(t, k), h1, h2⟩, if_pos ⟨h3, rfl⟩⟩
theorem sliceIn_iff {xs : List (V L)} {d : ℕ} : sliceIn D lf d = some xs ↔ ∃ w, find D d = some (.list w) ∧
    { w with frag := [] } = { lf with part := 0, frag := [] } ∧ w.frag.length < 2 ^ 30 ∧ xs = w.frag := by
  simp only [sliceIn, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, h1, h2⟩
    cases x with
    | list w =>
      obtain ⟨⟨h3, h4⟩, h5⟩ := Option.ite_none_right_eq_some.1 h2
      exact ⟨w, h1, h3, h4, (Option.some.inj h5).symm⟩
    | _ => cases h2
  · rintro ⟨w, h1, h2, h3, rfl⟩
    exact ⟨_, h1, if_pos ⟨h2, h3⟩⟩
theorem sumIn_iff : sumIn D z j = some lf ↔ ∃ e, below D (Plan.lg z.sid.m) (z.h - 130) (z.sid.members.idxOf j) = some e ∧
    if j = z.i ∨ j ∈ empties z then e = 0 ∧ lf = totLeaf z.sid z.b z.i 0 []
    else find D e = some (.list lf) ∧ lf = totLeaf z.sid z.b z.i j lf.frag := by
  rw [sumIn, Option.bind_eq_some_iff]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split_ifs with h1 h2
  · exact ⟨fun k => ⟨h2, (Option.some.inj k).symm⟩, fun k => by rw [k.2]⟩
  · exact ⟨fun k => (nomatch k), fun k => absurd k.1 h2⟩
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨x, h3, h4⟩
      cases x with
      | list w =>
        obtain ⟨h5, h6⟩ := Option.ite_none_right_eq_some.1 h4
        cases h6
        exact ⟨h3, h5⟩
      | _ => cases h4
    · rintro ⟨h3, h4⟩
      exact ⟨_, h3, if_pos h4⟩

theorem keySlot_h : (keySlot D z).h = 0 := by
  unfold keySlot
  cases e : keyIn D z with
  | none => rfl
  | some w => rw [Option.getD_some, (keyIn_iff.1 e).2]; rfl
theorem keySlot_l (w : (keyIn D z).isSome) : (keySlot D z).l = z.l := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 w
  rw [keySlot, e, Option.getD_some, (keyIn_iff.1 e).2]
  rfl
theorem sumSlot_h (w : (sumIn D z j).isSome) : (sumSlot D z j).h = z.sid.n + 1 := by
  obtain ⟨lf, e⟩ := Option.isSome_iff_exists.1 w
  rw [sumSlot, e, Option.getD_some]
  obtain ⟨a, -, h2⟩ := sumIn_iff.1 e
  split_ifs at h2
  · rw [h2.2]; rfl
  · rw [h2.2]; rfl
theorem sumSlot_names (hj : j ∈ z.sid.members) (w : (sumIn D z j).isSome) : (sumSlot D z j).sid = z.sid ∧ (sumSlot D z j).b = z.b ∧
    (sumSlot D z j).i = z.i ∧ ((sumSlot D z j).l = 0 ↔ j = z.i ∨ j ∈ empties z) := by
  obtain ⟨lf, e⟩ := Option.isSome_iff_exists.1 w
  rw [sumSlot, e, Option.getD_some]
  obtain ⟨a, -, h2⟩ := sumIn_iff.1 e
  split_ifs at h2 with k
  · rw [h2.2]; exact ⟨rfl, rfl, rfl, iff_of_true rfl k⟩
  · rw [h2.2]
    exact ⟨rfl, rfl, rfl, iff_of_false (fun e : j = 0 => by have := member hj; omega) k⟩
theorem open_whole (e : Shaped z) (hz : z.l ≤ 128) (w : Whole D z) :
    openRoot D [z] = z.sid.members.map (slot D z) ++ [keySlot D z] := by
  rw [open_position e hz, if_pos w]
theorem open_wholeT (e : Shaped z) (hz : ¬ z.l ≤ 128) (w : WholeT D z) : openRoot D [z] = z.sid.members.map (sumSlot D z) := by
  rw [open_total e hz, if_pos w, List.append_nil]

theorem leafDig_eq (lf : Leaf ℕ (V L)) : leafDig (digs p h h) lf =
    (h (.leaf { lf with frag := [] } (h (.list { lf with part := 0 })).1)).1 := by
  simp only [leafDig, stubDig, stub, Nat.unpair_pair, leaf_eq, list_eq]
theorem sliceIn_find {d xs} (e : sliceIn D lf d = some xs) : find D d = some (.list { lf with part := 0, frag := xs }) := by
  obtain ⟨w, h1, h2, -, rfl⟩ := sliceIn_iff.1 e
  rw [h1]
  cases w
  simp only [Leaf.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h2
  rfl
theorem leafDig_filled (hf : Tabled h D) {d} (h0 : lf.frag = []) (k : (sliceIn D lf d).isSome) :
    leafDig (digs p h h) (filled D lf d) = (h (.leaf lf d)).1 := by
  obtain ⟨xs, k⟩ := Option.isSome_iff_exists.1 k
  have e := find_head hf (sliceIn_find k)
  rw [leafDig_eq, filled, k, Option.getD_some]
  dsimp only
  rw [← e, ← h0]
theorem halves_find {t k} (e : halves D z = some (t, k)) : find D (z.h - 130) = some (.node t k) := by
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 e
  cases x <;> first | cases h2
  exact h1
theorem whole_root (hf : Tabled h D) (e : Shaped z) (w : Whole D z) :
    [z] = rootOn (digs p h h) z.sid z.b z.i z.l (z.sid.members.map (slot D z) ++ [keySlot D z]) := by
  obtain ⟨h1, h2, ⟨t, k⟩, h3, h4⟩ := w
  have ht : tree (digs p h h) (Plan.lg z.sid.m) ((z.sid.members.map (slot D z)).map (leafDig (digs p h h))) = t := by
    refine below_tree hf _ _ _ fun n hn => ?_
    by_cases c : n < z.sid.members.length
    · obtain ⟨y, a, b⟩ := h1 _ (List.getElem_mem c)
      obtain ⟨⟨t', k', d, a1, a2, a3⟩, -⟩ := leafIn_iff.1 a
      cases (Option.mem_def.1 h3).symm.trans a1
      rw [(nodup _).idxOf_getElem n c] at a2
      rw [a2, List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_map, slot, Option.mem_def.1 a,
        Option.elim_some, leafDig_filled hf (leafIn_frag a) b, ← find_head hf a3]
    · rw [h4 n hn (not_lt.1 c), List.getD_eq_default _ _ (by simpa using c)]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨⟨t', k', a1, a2⟩, -⟩ := keyIn_iff.1 hw
  cases (Option.mem_def.1 h3).symm.trans a1
  have hn := find_head hf (halves_find a1)
  rw [rootOn, List.dropLast_concat, List.getLast?_concat, ht, Option.elim_some, keySlot, hw, Option.getD_some, leaf_eq,
    ← find_head hf a2, node_eq, ← hn, root, Nat.add_sub_cancel' e.1, ← e.2.1, ← e.2.2.1]
theorem whole_total (hf : Tabled h D) (e : Shaped z) (w : WholeT D z) : [z] = root z.sid z.b z.i z.l
    (tree (digs p h h) (Plan.lg z.sid.m) (totalDigs (digs p h h) (z.sid.members.map (sumSlot D z)))) := by
  have ht : tree (digs p h h) (Plan.lg z.sid.m) (totalDigs (digs p h h) (z.sid.members.map (sumSlot D z))) = z.h - 130 := by
    refine below_tree hf _ _ _ fun n hn => ?_
    by_cases c : n < z.sid.members.length
    · have hj := List.getElem_mem c
      have k := (sumSlot_names hj (w.1 _ hj)).2.2.2
      obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 (w.1 _ hj)
      obtain ⟨d, a1, a2⟩ := sumIn_iff.1 a
      rw [(nodup _).idxOf_getElem n c] at a1
      rw [a1, totalDigs, List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_map]), List.getElem_map,
        List.getElem_map]
      split_ifs at a2 with c'
      · rw [if_pos (k.2 c'), a2.1]
      · rw [if_neg (mt k.1 c'), sumSlot, a, Option.getD_some, list_eq, ← find_head hf a2.1]
    · rw [w.2.1 n hn (not_lt.1 c), List.getD_eq_default _ _ (by rw [totalDigs, List.length_map, List.length_map]; exact not_lt.1 c)]
  rw [ht, root, Nat.add_sub_cancel' e.1, ← e.2.1, ← e.2.2.1]

def mark (r : List (Leaf ℕ (V L))) : Option (ℕ × Bool) := r.getLast?.map fun y => (y.h, decide (y.l = 0))
theorem mark_map {φ : Leaf ℕ (V L) → Leaf ℕ (V L)} (e : ∀ lf, (φ lf).l = lf.l ∧ (φ lf).h = lf.h) (r) :
    mark (r.map φ) = mark r := by
  simp only [mark, List.getLast?_map, Option.map_map, Function.comp_def, (e _).1, (e _).2]
theorem mark_concat (r : List (Leaf ℕ (V L))) (y) : mark (r ++ [y]) = some (y.h, decide (y.l = 0)) := by
  simp only [mark, List.getLast?_concat, Option.map_some]
theorem kind (r : List (Leaf ℕ (V L))) : (r = [] ∧ mark (openRoot D r) = none) ∨
    (∃ z : Leaf ℕ (V L), openRoot D r = r.map junk ++ [{ z with l := 0, h := 0 }] ∧ mark (openRoot D r) = some (0, true)) ∨
    (∃ z, r = [z] ∧ Shaped z ∧ z.l ≤ 128 ∧ Whole D z ∧ mark (openRoot D r) = some (0, false)) ∨
    (∃ z, r = [z] ∧ Shaped z ∧ ¬ z.l ≤ 128 ∧ WholeT D z ∧ ∃ n b, mark (openRoot D r) = some (n + 1, b) ∧ n ≤ 128) ∨
    ∃ z, r = [z] ∧ Shaped z ∧ (∃ r', openRoot D r = r' ++ [z]) ∧ ∃ n b, mark (openRoot D r) = some (n + 1, b) ∧ 128 < n := by
  rcases r with _ | ⟨z, r⟩
  · exact .inl ⟨rfl, rfl⟩
  by_cases e : r = [] ∧ Shaped z
  swap
  · exact .inr (.inl ⟨z, open_raw e, by rw [open_raw e, mark_concat]; rfl⟩)
  obtain ⟨rfl, e⟩ := e
  have part : ∀ r', openRoot D [z] = r' ++ [z] → ∃ z', [z] = [z'] ∧ Shaped z' ∧ (∃ r', openRoot D [z] = r' ++ [z']) ∧
      ∃ n b, mark (openRoot D [z]) = some (n + 1, b) ∧ 128 < n := fun r' k =>
    ⟨z, rfl, e, ⟨r', k⟩, z.h - 1, _, by rw [k, mark_concat, Nat.sub_add_cancel (by have := e.1; omega)], by have := e.1; omega⟩
  by_cases hz : z.l ≤ 128
  · by_cases w : Whole D z
    · exact .inr (.inr (.inl ⟨z, rfl, e, hz, w, by
        rw [open_whole e hz w, mark_concat, keySlot_h, keySlot_l w.2.1, decide_eq_false e.2.2.2.2.2]⟩))
    · exact .inr (.inr (.inr (.inr (part (_ ++ [keySlot D z]) (by rw [open_position e hz, if_neg w, List.append_assoc]; rfl)))))
  · by_cases w : WholeT D z
    · refine .inr (.inr (.inr (.inl ⟨z, rfl, e, hz, w, z.sid.n, ?_⟩)))
      have k := e.2.2.2.2.1
      exact ⟨_, by
        rw [open_wholeT e hz w, mark, List.getLast?_map, List.getLast?_eq_some_getLast k, Option.map_some, Option.map_some,
          sumSlot_h (w.1 _ (List.getLast_mem k))], e.2.2.2.1⟩
    · exact .inr (.inr (.inr (.inr (part _ (by rw [open_total e hz, if_neg w])))))
theorem junk_inj : Function.Injective (junk : Leaf ℕ (V L) → _) := fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ e => by
  simp only [junk, Leaf.mk.injEq, Nat.pair_eq_pair] at e ⊢
  tauto
structure Keeps (φ : Leaf ℕ (V L) → Leaf ℕ (V L)) : Prop where
  names : ∀ lf, (φ lf).sid = lf.sid ∧ (φ lf).b = lf.b ∧ (φ lf).i = lf.i ∧ (φ lf).l = lf.l ∧ (φ lf).h = lf.h
  frag : ∀ lf xs, φ { lf with frag := xs } = { φ lf with frag := xs }
  zero : ∀ lf, lf.l = 0 → φ lf = lf
  high : ∀ lf, lf.sid.n < lf.h → φ lf = lf
theorem Keeps.frag_eq {φ : Leaf ℕ (V L) → Leaf ℕ (V L)} (hφ : Keeps φ) (lf) : (φ lf).frag = lf.frag :=
  have := congrArg Leaf.frag (hφ.frag lf lf.frag)
  this
abbrev One (φ : Leaf ℕ (V L) → Leaf ℕ (V L)) (D : Finset (In (V L) × Ans L)) : Prop :=
  ∀ a b d e y z, (.leaf a d, y) ∈ D → (.leaf b e, z) ∈ D → φ a = φ b → d = e → a = b
theorem same_slot (hf : Tabled h D) {φ} (hφ : Keeps φ) (one : One φ D) {z' j'} {y y' : Leaf ℕ (V L) × ℕ}
    (a : leafIn D z j = some y) (b : (sliceIn D y.1 y.2).isSome) (a' : leafIn D z' j' = some y')
    (b' : (sliceIn D y'.1 y'.2).isSome) (e : φ (slot D z j) = φ (slot D z' j')) : slot D z j = slot D z' j' := by
  obtain ⟨xs, b⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨xs', b'⟩ := Option.isSome_iff_exists.1 b'
  simp only [slot, a, a', Option.elim_some, filled, b, b', Option.getD_some] at e ⊢
  rw [hφ.frag y.1, hφ.frag y'.1] at e
  obtain ⟨⟨_, _, _, -, -, f⟩, -⟩ := leafIn_iff.1 a
  obtain ⟨⟨_, _, _, -, -, f'⟩, -⟩ := leafIn_iff.1 a'
  obtain rfl : xs = xs' := congrArg Leaf.frag e
  have e1 : φ y.1 = φ y'.1 := by
    have k1 := (hφ.frag_eq y.1).trans (leafIn_frag a)
    have k2 := (hφ.frag_eq y'.1).trans (leafIn_frag a')
    generalize φ y.1 = u at e k1
    generalize φ y'.1 = u' at e k2
    cases u; cases u'
    simp only [Leaf.mk.injEq, and_true] at e k1 k2 ⊢
    exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2, k1.trans k2.symm⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := hφ.names y.1
  obtain ⟨m1, m2, m3, m4, m5⟩ := hφ.names y'.1
  have e2 : y.2 = y'.2 := by
    rw [find_head hf (sliceIn_find b), find_head hf (sliceIn_find b'), ← n1, ← n2, ← n3, ← n4, ← n5, ← m1, ← m2, ← m3, ← m4,
      ← m5, e1]
  rw [one _ _ _ _ _ _ (find_mem f).choose_spec.1 (find_mem f').choose_spec.1 e1 e2]
theorem inj_map (p : Game.Setup L) (hf : Tabled h D) {φ} (hφ : Keeps φ) (one : One φ D) :
    Function.Injective fun r => (openRoot D r).map φ := fun r r' e => by
  have el : mark (openRoot D r) = mark (openRoot D r') := by
    rw [← mark_map fun lf => (hφ.names lf).2.2.2, ← mark_map (fun lf => (hφ.names lf).2.2.2) (openRoot D r')]
    exact congrArg mark e
  dsimp only at e
  rcases kind (D := D) r with ⟨rfl, h1⟩ | ⟨z, e1, h1⟩ | ⟨z, rfl, s1, l1, w1, h1⟩ | ⟨z, rfl, s1, l1, w1, n1, b1, h1, k1⟩ |
      ⟨z, rfl, s1, ⟨r1, e1⟩, n1, b1, h1, k1⟩ <;>
    rcases kind (D := D) r' with ⟨rfl, h2⟩ | ⟨z', e2, h2⟩ | ⟨z', rfl, s2, l2, w2, h2⟩ | ⟨z', rfl, s2, l2, w2, n2, b2, h2, k2⟩ |
      ⟨z', rfl, s2, ⟨r2, e2⟩, n2, b2, h2, k2⟩ <;>
    replace el := h1.symm.trans (el.trans h2) <;>
    first | (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, Bool.true_eq_false, Bool.false_eq_true, and_false] at el; done) | (exfalso; simp only [Option.some.injEq, Prod.mk.injEq] at el; omega) | skip
  · rfl
  · have k : φ ∘ junk = junk := funext fun lf => hφ.zero _ rfl
    rw [e1, e2, List.map_append, List.map_append, List.map_map, List.map_map, k] at e
    exact List.map_injective_iff.2 junk_inj (List.append_inj_left' e rfl)
  · rw [open_whole s1 l1 w1, open_whole s2 l2 w2, List.map_append, List.map_append, List.map_map, List.map_map] at e
    obtain ⟨e, ek⟩ := List.append_inj' e (by simp only [List.length_map, List.length_singleton])
    rw [List.map_singleton, List.map_singleton, List.singleton_inj] at ek
    obtain ⟨k, a⟩ := Option.isSome_iff_exists.1 w1.2.1
    obtain ⟨k', a'⟩ := Option.isSome_iff_exists.1 w2.2.1
    obtain ⟨⟨_, _, -, f⟩, g⟩ := keyIn_iff.1 a
    obtain ⟨⟨_, _, -, f'⟩, g'⟩ := keyIn_iff.1 a'
    rw [keySlot, keySlot, a, a', Option.getD_some, Option.getD_some] at ek
    obtain rfl := one _ _ _ _ _ _ (find_mem f).choose_spec.1 (find_mem f').choose_spec.1 ek rfl
    have names := g.symm.trans g'
    simp only [keyLeaf, Leaf.mk.injEq, and_true] at names
    obtain ⟨m1, m2, m3, m4⟩ := names
    rw [← m1] at e
    have same : ∀ j ∈ z.sid.members, slot D z j = slot D z' j := fun j hj =>
      let ⟨_, b1, b2⟩ := w1.1 j hj; let ⟨_, c1, c2⟩ := w2.1 j (m1 ▸ hj)
      same_slot hf hφ one b1 b2 c1 c2 (List.map_inj_left.1 e j hj)
    rw [whole_root (p := p) hf s1 w1, whole_root (p := p) hf s2 w2, ← m1, ← m2, ← m3, ← m4, List.map_congr_left same, keySlot,
      keySlot, a, a']
    rfl
  · have fix : ∀ {z : Leaf ℕ (V L)}, WholeT D z → (z.sid.members.map (sumSlot D z)).map φ = z.sid.members.map (sumSlot D z) :=
      fun {z} w => by
        rw [List.map_map]
        exact List.map_congr_left fun j hj => hφ.high _ (by
          rw [sumSlot_h (w.1 j hj), (sumSlot_names hj (w.1 j hj)).1]; omega)
    rw [open_wholeT s1 l1 w1, open_wholeT s2 l2 w2, fix w1, fix w2] at e
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ s1.2.2.2.2.1
    obtain ⟨j', hj', ej⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hj : sumSlot D z j ∈ _)
    obtain ⟨a1, a2, a3, -⟩ := sumSlot_names hj (w1.1 j hj)
    obtain ⟨c1, c2, c3, -⟩ := sumSlot_names hj' (w2.1 j' hj')
    have m1 : z.sid = z'.sid := by rw [← a1, ← c1, ej]
    have m2 : z.b = z'.b := by rw [← a2, ← c2, ej]
    have m3 : z.i = z'.i := by rw [← a3, ← c3, ej]
    have m4 : z.l = z'.l := by
      have : empties z = empties z' := by
        rw [w1.2.2, w2.2.2, ← m1, ← m3]
        refine List.filter_congr fun j hj => decide_eq_decide.2 (and_congr_right fun n => ?_)
        have x1 := (sumSlot_names hj (w1.1 j hj)).2.2.2
        have x2 := (sumSlot_names (m1 ▸ hj) (w2.1 j (m1 ▸ hj))).2.2.2
        rw [← m1] at e
        rw [← List.map_inj_left.1 e j hj, x1, ← m3] at x2
        exact (or_iff_right n).symm.trans (x2.trans (or_iff_right n))
      have := (Denumerable.eqv (List ℕ)).symm.injective this
      omega
    rw [whole_total (p := p) hf s1 w1, whole_total (p := p) hf s2 w2, e, m1, m2, m3, m4]
  · rw [e1, e2, List.map_append, List.map_append] at e
    have := List.append_inj_right' e rfl
    have n1 := s1.1
    have n2 := s2.1
    rwa [List.map_singleton, List.map_singleton, hφ.high z (by have := s1.2.2.2.1; omega),
      hφ.high z' (by have := s2.2.2.2.1; omega)] at this

theorem filled_inj (hf : Tabled h D) {a b : Leaf ℕ (V L)} {d e} (ha : a.frag = b.frag) (k : filled D a d = filled D b e) :
    a = b ∧ d = e := by
  obtain ⟨s, n, i, l, j, x, xs⟩ := a
  obtain ⟨s', n', i', l', j', x', xs'⟩ := b
  simp only [filled, Leaf.mk.injEq] at k ha
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, k⟩ := k
  subst ha
  refine ⟨rfl, ?_⟩
  have len := congrArg List.length k
  cases e1 : sliceIn D ⟨s, n, i, l, j, x, xs⟩ d with
  | none =>
    cases e2 : sliceIn D ⟨s, n, i, l, j, x, xs⟩ e with
    | none => simpa only [e1, e2, Option.getD_none, List.length_replicate, Nat.add_right_inj] using len
    | some ys =>
      obtain ⟨_, -, -, h3, rfl⟩ := sliceIn_iff.1 e2
      simp only [e1, e2, Option.getD_none, Option.getD_some, List.length_replicate] at len
      omega
  | some ys =>
    cases e2 : sliceIn D ⟨s, n, i, l, j, x, xs⟩ e with
    | none =>
      obtain ⟨_, -, -, h3, rfl⟩ := sliceIn_iff.1 e1
      simp only [e1, e2, Option.getD_none, Option.getD_some, List.length_replicate] at len
      omega
    | some ys' =>
      simp only [e1, e2, Option.getD_some] at k
      rw [find_head hf (sliceIn_find e1), find_head hf (sliceIn_find e2), k]
theorem filled_ne {a : Leaf ℕ (V L)} {d} (xs : List (V L)) : (filled D a d).frag ≠ .replicate (2 ^ 30) 1 ++ xs := fun k => by
  unfold filled at k
  cases e : sliceIn D a d with
  | none =>
    rw [e, Option.getD_none] at k
    dsimp only at k
    have m : (1 : V L) ∈ List.replicate (2 ^ 30 + d) (0 : V L) :=
      k ▸ List.mem_append_left _ (List.mem_replicate.2 ⟨(Nat.two_pow_pos 30).ne', rfl⟩)
    exact one_ne_zero (List.eq_of_mem_replicate m)
  | some ys =>
    obtain ⟨_, -, -, h3, rfl⟩ := sliceIn_iff.1 e
    have len := congrArg List.length k
    simp only [e, Option.getD_some, List.length_append, List.length_replicate] at len
    omega
theorem openStub_inj (hf : Tabled h D) : Function.Injective (openStub D) := fun a b e => by
  unfold openStub at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨k1, k2⟩ := filled_inj hf (by exact h1.trans h2.symm) e
    cases a; cases b
    simp only [Leaf.mk.injEq] at k1 ⊢
    exact ⟨k1.1, Nat.pairEquiv.symm.injective (Prod.ext k1.2.1 k2), k1.2.2⟩
  · exact absurd (congrArg Leaf.frag e) (filled_ne _)
  · exact absurd (congrArg Leaf.frag e).symm (filled_ne _)
  · cases a; cases b
    simpa only [Leaf.mk.injEq, List.append_cancel_left_eq] using e
end Gyre.Async.Hashed.Opening
