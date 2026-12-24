import Refine.Pingo.Proof.Names.Hashes
/-! # The tree over the leaves of a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Common (Prog)

abbrev Nm.Falling := core.iter.adapters.rev.Rev (core.ops.range.Range Usize)
abbrev Nm.nextDown (it : Nm.Falling) := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
theorem Nm.next_down (it : Nm.Falling) : Nm.nextDown it ⦃ (o : Option Usize) (it' : Nm.Falling) =>
    it'.iter.start = it.iter.start ∧ if it.iter.start.val < it.iter.end.val then
      o = some it'.iter.end ∧ it'.iter.end.val + 1 = it.iter.end.val else o = none ⦄ := by
  obtain ⟨a, b⟩ := it
  simp only [Nm.nextDown, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  by_cases h : a.val < b.val
  · have one : (1#usize).val ≤ b.val := by simp; omega
    simp only [h, decide_true, if_true, dif_pos one, bind_tc_ok]
    simp; omega
  · simp [h]
/-- A loop on (a..n).rev(). I k holds once the turns from n - 1 down to k are done. -/
theorem Nm.falling_loop {σ β : Type} (body : Nm.Falling × σ → Result (ControlFlow (Nm.Falling × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a n : Usize) (s : σ) (han : a.val ≤ n.val) (h0 : I n.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < n.val → Nm.nextDown it = ok (some i, it') → I (i.val + 1) s →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I i.val s' ⦄)
    (hd : ∀ it it' s, Nm.nextDown it = ok (none, it') → I a.val s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨⟨a, n⟩⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start = a ∧ a.val ≤ x.1.iter.end.val ∧ x.1.iter.end.val ≤ n.val ∧ I x.1.iter.end.val x.2) _ _ _ ?_
    ⟨rfl, han, le_rfl, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h4, h2, h3⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, c', c⟩ := spec_imp_exists (Nm.next_down it)
  rw [h1] at c c'
  split at c
  · obtain ⟨rfl, c⟩ := c
    refine spec_mono (hs _ it it' s (by omega) (by omega) e (c ▸ h3)) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨c', by dsimp only; omega, by dsimp only; omega, h⟩, by dsimp only; omega⟩
  · subst c
    refine spec_mono (hd it it' s e (by rwa [show it.iter.end.val = a.val by omega] at h3)) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

/-- The digest of a node. -/
def Nm.nodeAt (nm : Bytes) (p : ℕ) (x y : Dig) : Dig := fix 64 (digest cshake "pingo/node" [nm, le 4 p, List.ofFn x, List.ofFn y])
theorem Nm.nodeOf_eq (nm p x y) : nodeOf nm p x y = pure (Nm.nodeAt nm p x y) := rfl
theorem Nm.pure_inj {α : Type} {a b : α} (h : (pure a : Prog Empty (fun _ => Unit) α) = pure b) : a = b := Prog.ret.inj h
theorem Nm.le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
theorem Nm.ofFn_dig (x : Digest) : List.ofFn (dig x) = bytes x.val := ofFn_fixed 64 _ (by simp)

theorem Nm.bang_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with c
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem Nm.bang_eq {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
abbrev Nm.zeros : Digest := Array.repeat 64#usize 0#u8
theorem Nm.dig_zero : dig Nm.zeros = 0 := by
  funext i
  simp only [Nm.zeros, dig, fixed, fix, bytes, Array.repeat_val, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem depth_spec (hw : Words64) (n : Usize) (h : n.val ≤ 2 ^ 32) : tree.depth n ⦃ d => d.val = Nat.clog 2 n.val ⦄ := by
  unfold tree.depth tree.depth_loop
  have m := hw.max
  have top : Nat.clog 2 n.val ≤ 32 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h
  refine loop.spec_decr_nat (fun d => 33 - d.val) (fun d => d.val ≤ Nat.clog 2 n.val) _ _ _ ?_ (by simp)
  intro d hd
  unfold tree.depth_loop.body
  have nb : UScalarTy.Usize.numBits = 64 := hw
  step as ⟨i, hi, _⟩
  have vi : i.val = 2 ^ d.val := by
    rw [hi, Nat.shiftLeft_eq, Usize.size, Usize.numBits, nb]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by norm_num) (show d.val < 64 by omega))
  split
  · rename_i c
    have c : 2 ^ d.val < n.val := by rw [← vi]; exact c
    step as ⟨e, he⟩
    exact ⟨by rw [he]; exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 c, by omega⟩
  · rename_i c
    have c : n.val ≤ 2 ^ d.val := by rw [← vi]; exact Nat.le_of_not_lt c
    have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).2 c
    simp only [spec_ok]
    omega
theorem Nm.one_shl (hw : Words64) (d : Usize) (h : d.val < 63) : (1#usize <<< d : Result Usize) ⦃ i => i.val = 2 ^ d.val ⦄ := by
  have nb : UScalarTy.Usize.numBits = 64 := hw
  step as ⟨i, hi, _⟩
  rw [hi, Nat.shiftLeft_eq, Usize.size, Usize.numBits, nb]
  simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by norm_num) (show d.val < 64 by omega))

theorem path_spec (hw : Words64) (nm : Bytes) (l) (nodes : Slice Digest) (k : Usize) (ht : IsTree nm l nodes.val)
    (hk : k.val < 2 ^ Nat.clog 2 l.length) : tree.path nodes k ⦃ r =>
      path (nodeOf nm) (leavesAt l (Nat.clog 2 l.length)) (Nat.clog 2 l.length) 0 (2 ^ Nat.clog 2 l.length + k.val) = pure (r.val.map dig) ⦄ := by
  obtain ⟨hl, ht⟩ := ht
  generalize Nat.clog 2 l.length = d at *
  have m := hw.max
  have bn : nodes.val.length ≤ Usize.max := nodes.property
  have d64 : d < 64 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
  unfold tree.path tree.path_loop
  step as ⟨i, hi⟩
  have vi : i.val = 2 ^ d := by rw [hi]; simp [hl]
  step as ⟨a, ha⟩
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => ∃ h ≤ d, s.1.length = h ∧ 2 ^ (d - h) ≤ s.2.val ∧ s.2.val < 2 * 2 ^ (d - h) ∧
    ∀ t, path (nodeOf nm) (leavesAt l d) (d - h) h s.2.val = pure t →
      path (nodeOf nm) (leavesAt l d) d 0 (2 ^ d + k.val) = pure (s.1.val.map dig ++ t)) _ _ _ ?_
    ⟨0, by omega, by simp, by simp; omega, by simp; omega, fun t e => by simpa [ha, vi] using e⟩
  rintro ⟨out, p⟩ ⟨h, hh, lo, p1, p2, hp⟩
  dsimp only at lo p1 p2 hp
  unfold tree.path_loop.body
  dsimp only
  split
  · rename_i c
    have c : 1 < p.val := c
    obtain ⟨e, he⟩ : ∃ e, d - h = e + 1 := by
      rcases hz : d - h with _ | e
      · rw [hz] at p2; omega
      · exact ⟨e, rfl⟩
    have big : 2 * 2 ^ (d - h) ≤ 2 * 2 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have x1 : (p ^^^ 1#usize).val = p.val ^^^ 1 := by simp
    have x2 : (p.val ^^^ 1) / 2 = p.val / 2 := by rw [Nat.xor_div_two]; simp
    rw [he, pow_succ] at p1 p2
    have x3 : 2 ^ (d - h) ≤ p.val ^^^ 1 ∧ p.val ^^^ 1 < 2 * 2 ^ (d - h) := by rw [he, pow_succ]; omega
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨o, ho⟩
    step as ⟨q, hq⟩
    refine ⟨⟨h + 1, by omega, by simp [ho, ← lo], ?_, ?_, fun t e' => ?_⟩, by omega⟩
    · rw [show d - (h + 1) = e by omega]; omega
    · rw [show d - (h + 1) = e by omega]; omega
    · rw [show d - (h + 1) = e by omega, hq] at e'
      rw [ho, List.map_append, List.append_assoc]
      refine hp _ ?_
      rw [he, path, ht h hh _ x3.1 x3.2, e', hy, getElem!_pos _ _ (by omega)]
      simp only [x1]
      rfl
  · rename_i c
    have c : p.val ≤ 1 := Nat.le_of_not_lt c
    have z : d - h = 0 := by
      rcases hz : d - h with _ | e
      · rfl
      · rw [hz, pow_succ] at p1; have : 0 < 2 ^ e := by positivity
        omega
    have := hp [] (by rw [z]; rfl)
    rw [List.append_nil] at this
    exact (spec_ok _).2 this

variable (hx : Laws)
include hx
theorem node_spec (nm : Slice U8) (hn : Short nm) (p : Usize) (x y : Digest) :
    tree.node nm p x y ⦃ r => dig r = Nm.nodeAt (bytes nm.val) p.val (dig x) (dig y) ⦄ := by
  unfold tree.node
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec hx (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  have e : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 p)).val = le 4 p.val := by
    rw [u32_to_le, UScalar.cast_val_eq, ← Nm.le_mod 4 p.val]; rfl
  rw [dig, fixed, hr, Nm.nodeAt, Nm.ofFn_dig, Nm.ofFn_dig]
  simp [parts, e]

theorem root_spec (hw : Words64) (nm : Slice U8) (hn : Short nm) (leaf) (k : Usize) (p : Slice Digest) (hp : p.length < 32)
    (hk : k.val < 2 ^ 32) : tree.root nm leaf k p ⦃ r =>
      climb (nodeOf (bytes nm.val)) (2 ^ p.length + k.val) (dig leaf) (p.val.map dig) = pure (dig r) ⦄ := by
  have m := hw.max
  unfold tree.root tree.root_loop
  step with Nm.one_shl hw p.len (by simp; scalar_tac) as ⟨i, hi⟩
  have : 2 ^ p.len.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by simp; scalar_tac)
  step as ⟨a, ha⟩
  refine index_loop _ (fun j s => climb (nodeOf (bytes nm.val)) (2 ^ p.length + k.val) (dig leaf) (p.val.map dig) =
    climb (nodeOf (bytes nm.val)) s.1.val (dig s.2) ((p.val.map dig).drop j)) _ _ _ _ (by simp) (by simp [ha, hi]) ?_ ?_
  · rintro j it it' ⟨x, h⟩ hj e hs
    have hj : j.val < p.val.length := by simpa using hj
    simp only [tree.root_loop.body, e, bind_tc_ok, core.num.Usize.is_multiple_of]
    have em : UScalar.is_multiple_of x 2#usize ⦃ b => b = true ↔ x.val % 2 = 0 ⦄ := by simp [UScalar.is_multiple_of]
    step with em as ⟨b, hb⟩
    refine spec_bind (Pₘ := fun y => dig y = if x.val % 2 = 0 then Nm.nodeAt (bytes nm.val) (x.val / 2) (dig h) (dig p.val[j.val])
      else Nm.nodeAt (bytes nm.val) (x.val / 2) (dig p.val[j.val]) (dig h)) ?_ fun y hy => ?_
    · split
      · rename_i c
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        rw [if_pos (hb.1 c), ← hu, ← hv]; exact node_spec hx nm hn u h v
      · rename_i c
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        rw [if_neg fun z => c (hb.2 z), ← hu, ← hv]; exact node_spec hx nm hn u v h
    · step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [hs, List.drop_eq_getElem_cons (by simpa using hj), climb, List.getElem_map, hz, hy]
      dsimp only
      split <;> rfl
  · rintro it it' ⟨x, h⟩ e hs
    simp only [tree.root_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨h, rfl, ?_⟩
    rw [hs, List.drop_eq_nil_of_le (by simp)]
    rfl

theorem build_spec (hw : Words64) (nm : Slice U8) (hn : Short nm) (l : Slice Digest) (hl : l.length ≤ 2 ^ 31) :
    tree.build nm l ⦃ r => IsTree (bytes nm.val) (l.val.map dig) r.val ⦄ := by
  have m := hw.max
  unfold tree.build tree.build_loop IsTree
  step with depth_spec hw l.len (by simp; scalar_tac) as ⟨d, hd⟩
  have hd : d.val = Nat.clog 2 l.val.length := by simpa using hd
  have top : d.val ≤ 31 := hd ▸ (Nat.clog_le_iff_le_pow (by norm_num)).2 hl
  have fit : l.val.length ≤ 2 ^ d.val := hd ▸ Nat.le_pow_clog (by norm_num) _
  have pw : 2 ^ d.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) top
  have p0 : 0 < 2 ^ d.val := by positivity
  rw [List.length_map, ← hd]
  step with Nm.one_shl hw d (by omega) as ⟨w, hw'⟩
  step as ⟨n, hn'⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n (array_clone _)) fun out ⟨eo, lo⟩ => ?_
  step as ⟨t, ht⟩
  step as ⟨s, back, hs1, hs2, hs3⟩
  have lt : l.len.val = l.val.length := by simp
  step as ⟨s1, hs4⟩
  · rw [hs2, ht, lt]; simp
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  have e0 : (back s1).val = List.replicate (2 ^ d.val) Nm.zeros ++ l.val ++
      List.replicate (2 ^ d.val - l.val.length) Nm.zeros := by
    rw [hs3, hs4]
    have ev : (out.setSlice! w.val l.val).val = out.val.setSlice! w.val l.val := by
      simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]
    rw [ev, eo, hn', hw', List.setSlice!]
    simp only [List.length_replicate, List.take_replicate, List.drop_replicate]
    rw [min_eq_left (show l.val.length ≤ _ by omega), List.take_length, min_eq_left (by omega)]
    congr 2; omega
  refine Nm.falling_loop _ (fun k (v : alloc.vec.Vec Digest) => v.val.length = 2 * 2 ^ d.val ∧
    (∀ p, 2 ^ d.val ≤ p → p < 2 * 2 ^ d.val → dig v.val[p]! = leavesAt (l.val.map dig) d.val p) ∧
    ∀ p, k ≤ p → p < 2 ^ d.val → dig v.val[p]! = Nm.nodeAt (bytes nm.val) p (dig v.val[2 * p]!) (dig v.val[2 * p + 1]!))
    _ _ _ _ (by simp; omega) ⟨by simp [e0]; omega, fun p p1 p2 => ?_, fun p p1 p2 => by omega⟩ ?_ ?_
  · rw [e0, List.append_assoc, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simpa using p1), leavesAt,
      List.getD_eq_getElem?_getD]
    simp only [List.length_replicate]
    by_cases c : p - 2 ^ d.val < l.val.length
    · rw [List.getElem_append_left c]; simp [c]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, Nm.dig_zero, List.getElem?_eq_none (by simpa using c)]; rfl
  · intro i it it' v i1 i2 e ⟨v1, v2, v3⟩
    have i1 : 1 ≤ i.val := i1
    simp only [tree.build_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨x, hx'⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    step with node_spec hx nm hn i x y as ⟨z, hz⟩
    step as ⟨u, put, _, hu⟩
    refine ⟨_, rfl, by simp [hu, v1], fun p p1 p2 => ?_, fun p p1 p2 => ?_⟩
    · rw [hu, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by omega), if_neg (by omega)]; exact v2 p p1 p2
    · rw [hu, alloc.vec.Vec.set_val_eq, Nm.bang_set _ _ _ _ (by omega), Nm.bang_set _ _ _ _ (by omega), Nm.bang_set _ _ _ _ (by omega),
        if_neg (show 2 * p ≠ i.val by omega), if_neg (show 2 * p + 1 ≠ i.val by omega)]
      split_ifs with c'
      · rw [hz, hx', hy, Nm.bang_eq, Nm.bang_eq, ha, hc, hb, c']
      · exact v3 p (by omega) p2
  · intro it it' v e ⟨v1, v2, v3⟩
    simp only [tree.build_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, v1, fun h => ?_⟩
    induction h with
    | zero => intro _ p p1 p2; rw [tree, v2 p p1 p2]; rfl
    | succ h ih =>
      intro hh p p1 p2
      have e : d.val - h = d.val - (h + 1) + 1 := by omega
      have q0 : 0 < 2 ^ (d.val - (h + 1)) := by positivity
      have q1 : 2 * 2 ^ (d.val - (h + 1)) ≤ 2 ^ d.val := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [tree, ih (by omega) _ (by rw [e, pow_succ]; omega) (by rw [e, pow_succ]; omega),
        ih (by omega) _ (by rw [e, pow_succ]; omega) (by rw [e, pow_succ]; omega), v3 p (by simp; omega) (by omega)]
      rfl

end Refine.Pingo
