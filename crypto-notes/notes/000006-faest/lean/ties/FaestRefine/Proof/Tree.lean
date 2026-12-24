import FaestRefine.Proof.Challenge
import FaestRefine.Proof.TreeComplete
/-! tree.rs: the tree from an opening -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem Env.getD_flat {α : Type} (f : Nat → Nat → α) (d : α) {n i j : Nat} (hi : i < n) (hj : j < E.P.N i) :
    (E.flat f n).getD (E.first i + j) d = f i j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flat_succ, List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · have := E.first_mono (show i + 1 ≤ n from c)
      rw [E.first_succ] at this
      rw [List.getElem?_append_left (by rw [length_flat]; omega), ← List.getD_eq_getElem?_getD, ih c]
    · rw [List.getElem?_append_right (by simp [length_flat]), length_flat, Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD, getD_tab _ _ _ hj]
theorem Env.flat_congr {α : Type} {f g : Nat → Nat → α} {n : Nat} (h : ∀ i < n, ∀ j, f i j = g i j) : E.flat f n = E.flat g n :=
  List.flatMap_congr fun i hi => congrArg _ (funext (h i (List.mem_range.1 hi)))
theorem Env.set_flat {α : Type} (f : Nat → Nat → α) (x : α) {n i j : Nat} (hi : i < n) (hj : j < E.P.N i) :
    (E.flat f n).set (E.first i + j) x = E.flat (fun i' j' => if i' = i ∧ j' = j then x else f i' j') n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [flat_succ, flat_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · have := E.first_mono (show i + 1 ≤ n from c)
      rw [E.first_succ] at this
      rw [List.set_append_left _ _ (by rw [length_flat]; omega), ih c]
      simp [Nat.ne_of_gt c]
    · rw [List.set_append_right _ _ (by simp [length_flat]), length_flat, Nat.add_sub_cancel_left, tab, range_map_set]
      exact congrArg₂ _ (E.flat_congr fun _ h _ => by simp [Nat.ne_of_lt h]) (by simp [tab])

theorem bitsL_split {n : Nat} (l : List (BitVec n)) (k : Nat) :
    (bitsL l).take (k * n) = bitsL (l.take k) ∧ (bitsL l).drop (k * n) = bitsL (l.drop k) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    obtain _ | k := k
    · simp
    · simp [bitsL_cons, Nat.succ_mul, Nat.add_comm (k * n), List.take_add, ← List.drop_drop, ih]

/-- Bytes `i·w … (i+1)·w` of an encoding hold entry `i`. -/
theorem bits_slice_entry {n w i : Nat} (hw : 8 * w = n) {a : List U8} {l : List (BitVec n)} (h : bits a = bitsL l)
    (hi : i < l.length) : bits (a.slice (i * w) ((i + 1) * w)) = toBits l[i] := by
  rw [List.slice, bits_take, bits_drop, h, show 8 * (i * w) = i * n by rw [← hw]; ring, (bitsL_split ..).2,
    show 8 * ((i + 1) * w - i * w) = 1 * n by rw [Nat.add_mul]; omega, (bitsL_split ..).1, List.drop_eq_getElem_cons hi]
  exact List.append_nil _
theorem bits_set_entry {n w i : Nat} (hw : 8 * w = n) {a s : List U8} {l : List (BitVec n)} {x : BitVec n} (h : bits a = bitsL l)
    (hi : i < l.length) (hs : bits s = toBits x) : bits (a.setSlice! (i * w) s) = bitsL (l.set i x) := by
  have hl : s.length = w := by have := congrArg List.length hs; simp at this; omega
  have ha : (i + 1) * w ≤ a.length := by
    have := congrArg List.length h
    subst hw
    rw [length_bits, bitsL_length, Nat.mul_left_comm] at this
    have := Nat.mul_le_mul_right w (show i + 1 ≤ l.length from hi)
    omega
  rw [Nat.add_mul] at ha
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_length, bits_append, bits_append, bits_take, bits_drop, h, hs, hl,
    show 8 * (i * w) = i * n by rw [← hw]; ring, show 8 * (i * w + w) = (i + 1) * n by rw [← hw]; ring, (bitsL_split ..).1,
    (bitsL_split ..).2, List.set_eq_take_append_cons_drop, if_pos hi]
  simp [bitsL]

variable {o : tree.Opening} {c : challenge.Chall3} {δ : E.C.Chal} {coms nodes} (ho : OpeningOf E o δ coms nodes)
include ho

theorem place_nodes_spec (v : alloc.vec.Vec K) (hv : v.val.length = 2 * E.P.L - 1) (rv : alloc.vec.Vec Usize)
    (hr : rv.val.map (·.val) = E.C.revealed δ) :
    tree.Tree.reconstruct_loop0 ⟨0#usize, rv.len⟩ o v rv ⦃ r => r.1 = o ∧ r.2.val.length = 2 * E.P.L - 1 ∧ nodeKeys r.2 =
      ((E.C.revealed δ).zip nodes).foldl (fun k an => k.setIfInBounds an.1 an.2) (nodeKeys v) ⦄ := by
  have hl : rv.val.length = (E.C.revealed δ).length := by simp [← hr]
  have hn := ho.enough
  have ho' : o.nodes.val.length = rv.val.length := by have := congrArg List.length ho.nodes; simp at this; omega
  refine index_loop _ (fun i (x : alloc.vec.Vec K) => x.val.length = 2 * E.P.L - 1 ∧ nodeKeys x =
    (((E.C.revealed δ).zip nodes).take i).foldl (fun k an => k.setIfInBounds an.1 an.2) (nodeKeys v)) _ _ _ _ (by simp)
    ⟨hv, rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [tree.Tree.reconstruct_loop0.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    step as ⟨q, hq⟩
    have hq' : q.val = (E.C.revealed δ)[i.val]'(by scalar_tac) := by simp [← hr, hq]
    have := (mem_revealed δ q.val).1 (hq' ▸ List.getElem_mem _)
    step
    have hg' : g.val = nodes[i.val]'(by scalar_tac) := by
      have := List.getElem_of_eq ho.nodes (i := i.val) (by simp; scalar_tac)
      simpa [hg] using this
    refine ⟨_, rfl, by simp [*], ?_⟩
    rw [List.take_succ_eq_append_getElem (by simp; scalar_tac), List.foldl_concat, ← h2, index_mut_back_post, nodeKeys_set,
      List.getElem_zip, hq', hg']
  · rintro it it' x e ⟨h1, h2⟩
    rw [List.take_of_length_le (by simp; omega)] at h2
    simp [tree.Tree.reconstruct_loop0.body, e, h1, h2]

theorem tree_reconstruct_spec
    (hc : ChalOf E c δ) (b : Bytes 16#usize) (iv : BitVec 128) (h : Enc b.val iv) :
    tree.Tree.reconstruct E.p o c b ⦃ t =>
      let lv := E.C.leaves (uhash E iv) iv (E.C.openedKeys iv δ nodes)
      SeedsOf E t.seeds.val δ lv ∧ bits t.leaf_commitments.val = (E.C.openedComs δ coms lv).flatMap bitsL ⦄ := by
  have hz := E.sizes
  unfold tree.Tree.reconstruct
  step with nodes_spec E as ⟨n, hn⟩
  step as ⟨g, hg⟩
  step as ⟨v, hv, hv'⟩
  · rfl
  step with revealed_nodes_spec E hc as ⟨rv, hr⟩
  step with place_nodes_spec E ho v (by rw [← hn, ← hv']) rv hr as ⟨o', w, ho', hw, hw'⟩
  subst o'
  step with hidden_nodes_spec E hc as ⟨hid, hh⟩
  step with complete_spec E h hw _ hid.deref (by simpa [alloc.vec.Vec.deref] using hh) as ⟨t, ht, _, _⟩
  step with leaf_commitment_bytes_spec E as ⟨wd, hwd⟩
  rw [hw', show nodeKeys v = E.C.noKeys by simp [nodeKeys, noKeys, hv, hg, hn], ← openedKeys] at ht
  generalize E.C.openedKeys iv δ nodes = k at ht ⊢
  let f (n i j : Nat) := if i < n ∧ j = E.C.idx δ i then (0, coms.getD i 0) else E.C.leafAt (uhash E iv) iv k i j
  refine index_loop _ (fun n (t : tree.Tree) => LeavesOf E t.seeds t.leaf_commitments (E.flat (f n) E.tau)) _ _ _ _ (by simp)
    (by simpa [f] using ht) ?_ ?_
  · intro i it it' t hi e ht
    rw [E.p_tau] at hi
    have hj : E.C.idx δ i.val < E.P.N i.val := idx_lt δ _
    have hN : E.P.N i.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by have := Params.d_le_d0 E.P i.val; omega)
    have hm := E.first_mono (show i.val + 1 ≤ E.tau by omega)
    rw [E.first_succ, E.first_tau] at hm
    simp only [tree.Tree.reconstruct_loop1.body, e, bind_tc_ok]
    step with hidden_leaf_spec E hc i hi as ⟨j, hj'⟩
    step with leaf_index_spec E i j (by omega) (by omega) as ⟨q, hq⟩
    have h1 := congrArg List.length ht.seeds
    have h2 := congrArg List.length ht.coms
    have h3 := congrArg List.length ho.coms
    simp [E.length_flat, E.first_tau, ← hwd, Nat.mul_left_comm] at h1 h2 h3
    have : (q.val + 1) * wd.val ≤ E.P.L * wd.val := Nat.mul_le_mul_right _ (by omega)
    have : (i.val + 1) * wd.val ≤ E.tau * wd.val := Nat.mul_le_mul_right _ (by omega)
    have : E.P.L * wd.val ≤ 22528 * 48 := Nat.mul_le_mul (by omega) (by omega)
    have : E.tau * wd.val ≤ 17 * 48 := Nat.mul_le_mul (by omega) (by omega)
    step*
    · rw [s_post1, s1_post1, i9_post, i7_post, i8_post, i12_post, i10_post, i11_post, Nat.add_mul, Nat.add_mul]; omega
    have e : E.flat (f (i.val + 1)) E.tau = (E.flat (f i.val) E.tau).set q.val (0, coms.getD i.val 0) := by
      rw [hq, hj', E.set_flat _ _ hi hj]
      refine E.flat_congr fun a _ b => ?_
      simp only [f]; grind
    refine ⟨_, rfl, e ▸ ⟨?_, ?_⟩⟩
    · simp [index_mut_back_post, List.map_set, ht.seeds, hg]
    · rw [List.map_set, show (index_mut_back1 s2).val = t.leaf_commitments.val.setSlice! (q.val * wd.val) s2.val by
        simp [s_post2, i7_post, alloc.vec.Vec.val, alloc.vec.Vec.setSlice!]]
      refine bits_set_entry hwd ht.coms (by simp [E.length_flat, E.first_tau]; omega) ?_
      rw [s2_post, s1_post, i10_post, i12_post, i11_post, bits_slice_entry hwd ho.coms (by simpa)]
      simp [Vector.getD, hi]
  · intro it it' t e ht
    simp only [tree.Tree.reconstruct_loop1.body, e, bind_tc_ok, spec_ok]
    rw [E.p_tau] at ht
    refine ⟨_, rfl, ⟨by simpa [E.length_flat, E.first_tau] using congrArg List.length ht.seeds, fun i hi j hj => ?_⟩, ?_⟩
    · have := congrArg (·.getD (E.first i + j) (0 : K).val) ht.seeds
      erw [List.getD_map, List.getD_map (d := (0, 0)) (f := Prod.fst), E.getD_flat _ _ hi hj] at this
      rw [this, leaves_getD_getD _ _ _ hi hj]
      simp only [f, hi, true_and]; split <;> rfl
    · rw [ht.coms, openedComs_leaves]
      simp only [Env.flat, bitsL, List.map_flatMap, List.flatMap_assoc, List.flatMap_map, tab, List.map_map]
      refine List.flatMap_congr fun i hi => List.flatMap_congr fun j _ => ?_
      simp only [f, Function.comp, List.mem_range.1 hi, true_and]; split <;> rfl

end FaestRefine
