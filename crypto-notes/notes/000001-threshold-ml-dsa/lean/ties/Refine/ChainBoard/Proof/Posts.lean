import Refine.ChainBoard.Proof.Sizes
import Refine.ChainBoard.Proof.PostsFields

/-! # Replies, heads, bundles and stored tables -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Rust Fields
open Refine.Seed (dig SetupOk)
open Refine.Seed.Log (frame Short fieldAt within pieces range)
open Refine.Seed.Log.Proof (frame_length nats_lt nats_slice nats_getD within_eq cut_spec pieces_some signed_part
  frame_of_field reply_fields digest_at_spec dig_at dig_inj part_digest_spec)

namespace Posts

theorem digest_val : varve.wire.DIGEST.val = 48 := by unfold varve.wire.DIGEST; rfl

theorem splits_inj {b s s' p p'} (h : Splits b s p) (h' : Splits b s' p') : s = s' ∧ p = p' := by
  obtain ⟨x, y, r, h1, h2, rfl⟩ := h
  obtain ⟨x', y', r', h1', h2', e⟩ := h'
  obtain ⟨a1, a2, rfl⟩ := two.1 h1
  obtain ⟨b1, b2, rfl⟩ := two.1 h1'
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := frame_inj a1 b1 e
  obtain ⟨rfl, rfl⟩ := frame_inj a2 b2 e'
  exact ⟨rfl, fields_inj h2 h2'⟩

theorem split_loop_spec (b : Slice U8) (a : Usize) (ha : a.val ≤ b.length) :
    posts.split_loop b (alloc.vec.Vec.new _) a true ⦃ r =>
      (r.2 = true → Fields ((nats b.val).drop a.val) (r.1.val.map fun y => nats y.val)) ∧
      (r.2 = false → ∀ p, ¬ Fields ((nats b.val).drop a.val) p) ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  unfold posts.split_loop
  refine loop.spec_decr_nat (fun x => 2 * (b.length - x.2.1.val) + if x.2.2 then 1 else 0)
    (fun x => x.1.length ≤ x.2.1.val ∧ x.2.1.val ≤ b.length ∧
      (x.2.2 = true → (∀ p ∈ x.1.val, Short (nats p.val)) ∧ (nats b.val).drop a.val =
        (x.1.val.map fun y => nats y.val).flatMap frame ++ (nats b.val).drop x.2.1.val) ∧
      (x.2.2 = false → ∀ p, ¬ Fields ((nats b.val).drop a.val) p)) _ _ _ ?_ ⟨by simp, ha, by simp, by simp⟩
  rintro ⟨parts, at', whole⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold posts.split_loop.body
  rcases whole with _ | _
  · simpa using h4
  obtain ⟨h3, h5⟩ := h3 rfl
  have hs : ∀ p ∈ parts.val.map fun y => nats y.val, Short p := by simpa using h3
  simp only [if_true]
  split
  · rename_i hlt
    have hlt : at'.val < b.length := by scalar_tac
    apply spec_bind (end_spec b at')
    rintro o (⟨rfl, hn⟩ | ⟨e, rfl, he⟩)
    · simp only [spec_ok]
      refine ⟨⟨h1, h2, by simp, fun _ p hp => ?_⟩, by simp⟩
      obtain ⟨qs, rfl, e⟩ := cancel hs hp.1 (h5.symm.trans hp.2)
      rcases qs with _ | ⟨q, qs⟩
      · have := congrArg List.length e
        simp only [List.length_drop, List.flatMap_nil, List.length_nil] at this; omega
      · exact hn q _ (hp.1 q (by simp)) e
    · obtain ⟨e1, e2, e3, e4, e5⟩ := he
      dsimp only
      step as ⟨i1, hi1⟩
      step as ⟨s, hs1, hs2⟩
      simp only [bytes.bytes.Bytes.copy_from_slice, bind_tc_ok]
      step as ⟨v, hv⟩
      have es : nats s.val = within (nats b.val) (at'.val + 4, e.val) := by rw [hs1, nats_slice, hi1]
      refine ⟨by simp only [alloc.vec.Vec.length, hv, List.length_append, List.length_singleton] at *; omega, by omega,
        fun _ => ⟨fun p hp => ?_, ?_⟩, by simp, by simp only [if_true]; omega⟩
      · rcases List.mem_append.1 (hv ▸ hp) with c | c
        · exact h3 p c
        · rw [List.mem_singleton.1 c, es]; exact e3
      · rw [hv, h5, e5, ← es]; simp
  · rename_i hge
    simp only [spec_ok]
    refine ⟨fun _ => ⟨hs, ?_⟩, by simp⟩
    rw [h5, List.drop_of_length_le (by scalar_tac), List.append_nil]

theorem split_spec (b : Slice U8) : posts.split b ⦃ r =>
    (∀ x ∈ r, Splits (nats b.val) (nats x.1.val) (x.2.val.map fun y => nats y.val)) ∧
    (r = none → ∀ s p, ¬ Splits (nats b.val) s p) ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  unfold posts.split
  apply spec_bind (cut_spec b 0#u16)
  intro o ho
  rcases o with _ | ⟨s, s'⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    refine ⟨by simp, fun _ s p ⟨x, y, r, h1, _, e⟩ => ?_⟩
    obtain ⟨a1, a2, rfl⟩ := two.1 h1
    obtain ⟨f1, -, f2, -⟩ := reply_fields e a1 a2
    simp [pieces, f1, f2] at ho
  simp only [branch_some, bind_tc_ok]
  obtain ⟨⟨x, y, z⟩, hp, e⟩ := Option.map_eq_some_iff.1 ho.symm
  obtain ⟨f1, f2, g1, g2, g3, -⟩ := pieces_some hp
  have es : s.to.val = y.2 := (congrArg (·.1.2) e).symm
  have hx := frame_of_field (nats_lt _) f1
  have hy := frame_of_field (nats_lt _) f2
  have eb : nats b.val = frame (within (nats b.val) x) ++ frame (within (nats b.val) y) ++ (nats b.val).drop s.to.val := by
    rw [List.append_assoc, es, ← hy.1, ← hx.1]; rfl
  have h2 : Fields _ [within (nats b.val) x, within (nats b.val) y] := two.2 ⟨hx.2.1, hy.2.1, rfl⟩
  apply spec_bind (split_loop_spec b s.to (by omega))
  rintro ⟨parts, whole⟩ ⟨h3, h4⟩
  simp only [uncurry_apply_pair]
  rcases whole with _ | _
  · simp only [Bool.false_eq_true, if_false, spec_ok]
    refine ⟨by simp, fun _ s' p ⟨x', y', r, h1, hr, e'⟩ => h4 rfl p ?_⟩
    obtain ⟨a1, a2, rfl⟩ := two.1 h1
    rw [eb, List.append_assoc, List.append_assoc] at e'
    obtain ⟨-, e'⟩ := frame_inj hx.2.1 a1 e'
    rw [(frame_inj hy.2.1 a2 e').2]; exact hr
  simp only [if_true]
  step as ⟨s1, hs1⟩
  simp only [bytes.bytes.Bytes.copy_from_slice, bind_tc_ok, spec_ok]
  refine ⟨?_, by simp⟩
  rintro _ ⟨⟩
  have : nats s1.val = frame (within (nats b.val) x) ++ frame (within (nats b.val) y) := by
    rw [← signed_part (nats_lt _) f1 f2, ← es, hs1, ← nats_slice]
  exact ⟨_, _, _, this ▸ h2, h3 rfl, by rw [this]; exact eb⟩

theorem head_cons {b : List U8} {e : ℕ} (h6 : 6 ≤ e) (he : e ≤ b.length) :
    within (nats b) (0 + 4, e) = b[4].val :: b[5].val :: within (nats b) (6, e) := by
  rw [within_eq, within_eq, List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega),
    show e - (0 + 4) = e - 6 + 1 + 1 by omega]
  simp [nats]

theorem fits_spec (hw : Wide) (st p b) (hs : SetupOk st) :
    posts.fits st p b ⦃ y => y = true ↔ Fits st (post p) (nats b.val) ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  have hd := digest_val
  have big := usize_big
  unfold posts.fits
  apply spec_bind (end_spec b 0#usize)
  rintro o (⟨rfl, hn⟩ | ⟨e, rfl, he⟩)
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, c, r, s, h, -⟩
    obtain ⟨a1, -, a3⟩ := two.1 h
    exact hn _ _ a1 a3
  have he : At (nats b.val) 0 e.val := he
  have key : ∀ c r s, Fields (nats b.val) [p.step.val :: c :: r, s] →
      within (nats b.val) (0 + 4, e.val) = p.step.val :: c :: r ∧ (nats b.val).drop e.val = frame s ∧ Short s := fun c r s h =>
    let ⟨a1, a2, a3⟩ := two.1 h
    ⟨(he.unique a1 a3).1, (he.unique a1 a3).2, a2⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := id he
  dsimp only
  split
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, c, r, s, h, -⟩
    rw [(key c r s h).1] at e4
    simp only [List.length_cons] at e4; scalar_tac
  have h6 : 6 ≤ e.val := by scalar_tac
  have hc := head_cons h6 (b := b.val) (by omega)
  have lr : (within (nats b.val) (6, e.val)).length = e.val - 6 := by rw [hc] at e4; simp only [List.length_cons] at e4; omega
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, -⟩
    rw [hl] at h; simp only [post] at h; scalar_tac
  rename_i hsz
  have hsz : (nats b.val).length = (post p).size := by rw [hl]; simp only [post]; scalar_tac
  apply spec_bind (end_spec b e)
  intro o1 ho1
  apply spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun _ _ => rfl) o1 _)
  intro c hc'
  have l5 : 5 < b.val.length := by omega
  have sig : c = true ↔ ∃ s, Short s ∧ (nats b.val).drop e.val = frame s := by
    rw [hc', decide_eq_true_iff]
    rcases ho1 with ⟨rfl, hn⟩ | ⟨e', rfl, h'⟩
    · exact ⟨nofun, fun ⟨s, a, a'⟩ => absurd (a'.trans (List.append_nil _).symm) (hn _ _ a)⟩
    · constructor
      · intro h
        have : e'.val = b.length := by rw [Option.some.inj h]; simp
        exact ⟨_, h'.2.2.1, by rw [h'.2.2.2.2, List.drop_of_length_le (i := e'.val) (by omega), List.append_nil]⟩
      · rintro ⟨s, a, a'⟩
        have := congrArg List.length (h'.unique a (a'.trans (List.append_nil _).symm)).2
        have := h'.2.1
        simp only [List.length_drop, List.length_nil] at *
        congr 1; scalar_tac
  have all : Fits st (post p) (nats b.val) ↔ c = true ∧ b.val[4].val = p.step.val ∧
      (i.val = 0 ∨ i.val = st.n.val ∧ 0 < maxPart st p.step.val) ∧ 48 * i.val ≤ e.val - 6 := by
    rw [sig, hi, ← lr]
    constructor
    · rintro ⟨-, c, r, s, h, h1, h2⟩
      obtain ⟨k1, k2, k3⟩ := key c r s h
      rw [hc, List.cons.injEq, List.cons.injEq] at k1
      obtain ⟨k1, rfl, rfl⟩ := k1
      exact ⟨⟨s, k3, k2⟩, k1, h1, h2⟩
    · rintro ⟨⟨s, a, a'⟩, k1, h1, h2⟩
      refine ⟨hsz, _, _, s, two.2 ?_, h1, h2⟩
      simp only [post, ← k1, ← hc]
      exact ⟨e3, a, by rw [← a']; exact e5⟩
  rw [all]
  have i8 : i.val < 256 := by scalar_tac
  have ci : (core.convert.num.FromUsizeU8.from i).val = i.val := by simp
  split
  swap
  · rename_i hcf
    simp only [spec_ok, hcf, false_and, Bool.false_eq_true]
  step as ⟨i4, hi4⟩
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨-, h, -⟩
    scalar_tac
  have h4 : b.val[4].val = p.step.val := by scalar_tac
  split
  · step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    simp only [decide_eq_true_iff]
    scalar_tac
  split
  swap
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac
  apply spec_bind (max_part_spec hw hs p.step)
  intro m hm
  split
  · step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    simp only [decide_eq_true_iff]
    scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac

theorem part_spec (b : Slice U8) (j : U16) (hj : 1 ≤ j.val) :
    posts.part b j ⦃ d => d.map dig = partOf (nats b.val) j.val ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  have hd := digest_val
  have big := usize_big
  unfold posts.part partOf
  simp only [lift, bind_tc_ok]
  have cj : (core.convert.num.FromUsizeU16.from j).val = j.val := by simp
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨a, ha⟩
  step as ⟨i3, h3⟩
  split
  swap
  · rw [spec_ok, if_neg (by rw [hl]; scalar_tac)]; rfl
  step as ⟨i5, h5⟩
  have e5 : (nats b.val).getD 5 0 = i5.val := by rw [nats_getD _ _ (by scalar_tac), h5]
  split
  · step as ⟨d, hd'⟩
    rw [if_pos (by rw [hl, e5]; scalar_tac), Option.map_some, dig_at d b.val a.val hd' (by scalar_tac),
      show a.val = 6 + 48 * (j.val - 1) by scalar_tac]
    rfl
  · rw [spec_ok, if_neg (by rw [hl, e5]; scalar_tac)]; rfl

theorem body_spec (b : Slice U8) : posts.body b ⦃ r => ∀ y, r.map (fun x => nats x.val) = some y ↔
    ∃ step count rest, Begins (nats b.val) (step :: count :: y) rest ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  unfold posts.body
  apply spec_bind (end_spec b 0#usize)
  rintro o (⟨rfl, hn⟩ | ⟨e, rfl, he⟩)
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact fun y => ⟨nofun, fun ⟨_, _, _, h1, h2⟩ => absurd h2 (hn _ _ h1)⟩
  have he : At (nats b.val) 0 e.val := he
  obtain ⟨e1, e2, e3, e4, e5⟩ := id he
  simp only [branch_some, bind_tc_ok]
  split
  · simp only [spec_ok]
    refine fun y => ⟨nofun, fun ⟨_, _, _, h1, h2⟩ => ?_⟩
    rw [(he.unique h1 h2).1] at e4
    simp only [List.length_cons] at e4; scalar_tac
  have hc := head_cons (show 6 ≤ e.val by scalar_tac) (b := b.val) (by omega)
  step as ⟨s, hs1, hs2⟩
  intro y
  rw [Option.map_some, hs1, nats_slice, Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨_, _, _, hc ▸ e3, hc ▸ e5⟩
  · rintro ⟨_, _, _, h1, h2⟩
    have := (he.unique h1 h2).1
    rw [hc] at this
    exact (List.cons.inj (List.cons.inj this).2).2

theorem bundle_spec (hw : Wide) (parts : Slice (Slice U8)) (h : (parts.val.map fun p => p.length + 4).sum < 2 ^ 64) :
    posts.bundle parts ⦃ v => nats v.val = parts.val.flatMap fun p => frame (nats p.val) ⦄ := by
  unfold Wide at hw
  unfold posts.bundle posts.bundle_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val = (parts.val.take k).flatMap (fun p => frame (nats p.val)) ∧
    v.length = ((parts.val.take k).map fun p => p.length + 4).sum) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi' : i.val < parts.val.length := by simpa using hi
    unfold posts.bundle_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    have le := Refine.Seed.Log.Proof.sum_take_le (parts.val.map fun p => p.length + 4) (i.val + 1)
    rw [← List.map_take, List.take_succ_eq_append_getElem hi', ← hp, List.map_append, List.sum_append, ← h2] at le
    simp only [List.map_singleton, List.sum_singleton] at le
    apply spec_bind (push_sized_spec v p (by omega))
    rintro v' ⟨e1, e2⟩
    refine ⟨v', rfl, ?_, ?_⟩
    · rw [e1, h1, List.take_succ_eq_append_getElem hi', ← hp]; simp
    · rw [e2, h2, List.take_succ_eq_append_getElem hi', ← hp]; simp; omega
  · rintro it it' v e ⟨h1, -⟩
    unfold posts.bundle_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨v, rfl, by rw [h1, List.take_of_length_le (by simp)]⟩

theorem store_spec (hw : Wide) (joins table : Slice U8) (h : 4 + joins.length + table.length < 2 ^ 64) :
    posts.store joins table ⦃ v => nats v.val = frame (nats joins.val) ++ nats table.val ⦄ := by
  unfold Wide at hw
  unfold posts.store
  dsimp only
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  apply spec_bind (push_sized_spec _ joins (by simp only [alloc.vec.Vec.length, with_capacity_val, List.length_nil]; omega))
  rintro o ⟨e1, e2⟩
  simp only [alloc.vec.Vec.length, with_capacity_val, List.length_nil] at e1 e2
  refine spec_mono (extend_spec _ _ (by rw [e2]; simp only [Slice.length] at *; omega)) fun v hv => ?_
  rw [hv, nats_append, e1]; rfl

theorem unstore_spec (b : Slice U8) : posts.unstore b ⦃ r =>
    ∀ x y, r.map (fun z => (nats z.1.val, nats z.2.val)) = some (x, y) ↔ Begins (nats b.val) x y ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  unfold posts.unstore
  apply spec_bind (end_spec b 0#usize)
  rintro o (⟨rfl, hn⟩ | ⟨e, rfl, he⟩)
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact fun x y => ⟨nofun, fun ⟨h1, h2⟩ => absurd h2 (hn _ _ h1)⟩
  have he : At (nats b.val) 0 e.val := he
  obtain ⟨e1, e2, e3, e4, e5⟩ := id he
  simp only [branch_some, bind_tc_ok]
  step as ⟨s, hs1, hs2⟩
  step as ⟨t, ht⟩
  intro x y
  have es : nats s.val = within (nats b.val) (0 + 4, e.val) := by rw [hs1, nats_slice]
  have et : nats t.val = (nats b.val).drop e.val := by rw [ht]; simp [nats, List.map_drop]
  rw [Option.map_some, Option.some.injEq, Prod.mk.injEq, es, et]
  exact ⟨fun ⟨a, a'⟩ => ⟨a ▸ e3, a ▸ a' ▸ e5⟩, fun ⟨a, a'⟩ => he.unique a a'⟩

theorem slice_spec [chain_prepared.Ext] (b : Slice U8) (x y : Usize) (h1 : x.val ≤ y.val) (h2 : y.val ≤ b.val.length) :
    bytes.bytes.Bytes.slice (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Usize) b { start := x, «end» := y }
      ⦃ s => nats s.val = within (nats b.val) (x.val, y.val) ⦄ := by
  simp [bytes.bytes.Bytes.slice, core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound, bytes.bytes.Bytes.first, bytes.bytes.Bytes.past, h1, h2,
    within_eq, nats, List.map_take, List.map_drop]

variable [chain_prepared.Ext] {H : Refine.Seed.Log.Calls}

/-- The part p is the one that the head names for reader j, within the bound. -/
def Named (H : Refine.Seed.Log.Calls) (signed : List ℕ) (most j : ℕ) (p : List ℕ) : Prop :=
  p.length ≤ most ∧ H.part p = (partOf signed j).getD (H.part [])

theorem owed_spec (hH : Refine.Seed.Log.CallsAre H) (b : Slice U8) (a : Usize) (signed : Slice U8) (j : U16)
    (hj : 1 ≤ j.val) (most : Usize) : posts.owed b a signed j most ⦃ r =>
      (r = none ∧ ∀ p rest, Short p → (nats b.val).drop a.val = frame p ++ rest → ¬ Named H (nats signed.val) most.val j.val p) ∨
      ∃ e d, r = some (e, d) ∧ At (nats b.val) a.val e.val ∧ dig d = H.part (within (nats b.val) (a.val + 4, e.val)) ∧
        Named H (nats signed.val) most.val j.val (within (nats b.val) (a.val + 4, e.val)) ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  unfold posts.owed
  apply spec_bind (end_spec b a)
  rintro o (⟨rfl, hn⟩ | ⟨e, rfl, he⟩)
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact .inl ⟨trivial, fun p rest h1 h2 => absurd h2 (hn _ _ h1)⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := id he
  simp only [branch_some, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨s, hs1, hs2⟩
  have es : nats s.val = within (nats b.val) (a.val + 4, e.val) := by rw [hs1, nats_slice, hi]
  apply spec_bind (part_digest_spec H hH s)
  intro d hd
  apply spec_bind (part_spec signed j hj)
  intro o1 ho1
  refine spec_bind (?_ : _ ⦃ (n : Array U8 48#usize) => dig n = (partOf (nats signed.val) j.val).getD (H.part []) ⦄) ?_
  · rw [← ho1]
    rcases o1 with _ | n
    · simp only [lift, bind_tc_ok]
      refine spec_mono (part_digest_spec H hH _) fun n hn => ?_
      rw [hn]; simp [nats, Std.Array.empty]
    · simp
  intro n hn
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · simp only [spec_ok]
    refine .inl ⟨trivial, fun p rest a1 a2 a3 => ?_⟩
    rw [← (he.unique a1 a2).1] at a3
    have := a3.1; scalar_tac
  rw [array_ne]; simp only [bind_tc_ok]
  split
  · rename_i hne
    simp only [spec_ok]
    refine .inl ⟨trivial, fun p rest a1 a2 a3 => ?_⟩
    have := a3.2
    rw [← (he.unique a1 a2).1, ← es, ← hd, ← hn, dig_inj] at this
    simp [this] at hne
  · rename_i hne
    have : d = n := by simpa using hne
    simp only [spec_ok]
    exact .inr ⟨e, d, rfl, he, by rw [hd, es], by scalar_tac, by rw [← es, ← hd, ← hn, this]⟩

/-- The parties of a set below k, rising. -/
def below (x : U128) (k : ℕ) : List ℕ := (List.range' 1 (k - 1)).filter fun j => x.val.testBit (j - 1)

omit [chain_prepared.Ext] in
theorem sort_parties (x : U128) : (parties x).sort (· ≤ ·) = below x 129 := by
  have e : parties x = (below x 129).toFinset := by
    ext j; simp only [mem_parties, below, List.mem_toFinset, List.mem_filter, List.mem_range'_1]
    exact ⟨fun ⟨a, b, c⟩ => ⟨by omega, c⟩, fun ⟨a, c⟩ => ⟨by omega, by omega, c⟩⟩
  rw [e, below, List.toFinset_sort _ ((List.nodup_range' ..).filter _)]
  exact ((List.pairwise_lt_range' ..).filter _).imp le_of_lt

omit [chain_prepared.Ext] in
theorem below_succ (x : U128) {k : ℕ} (hk : 1 ≤ k) :
    below x (k + 1) = below x k ++ if x.val.testBit (k - 1) then [k] else [] := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [below, Nat.add_sub_cancel, List.range'_concat, List.filter_append, Nat.one_mul, Nat.add_comm 1 k]
  split <;> simp [*]

omit [chain_prepared.Ext] in
theorem below_prefix (x : U128) {k : ℕ} (hk : k ≤ 129) : ∃ l, below x 129 = below x k ++ l := by
  refine ⟨(List.range' (1 + (k - 1)) (128 - (k - 1))).filter fun j => x.val.testBit (j - 1), ?_⟩
  rw [below, below, ← List.filter_append, List.range'_append_1]
  congr 2; omega

theorem unbundle_spec (hH : Refine.Seed.Log.CallsAre H) (b signed : Slice U8) (readers : U128) (most : Usize) :
    posts.unbundle b signed readers most ⦃ r =>
      ∀ l, r.map (fun v => v.val.map fun x => (dig x.1, nats x.2.val)) = some l ↔
        ∃ parts, Bundles H.part (nats b.val) (nats signed.val) (parties readers) most.val parts ∧
          l = parts.map fun p => (H.part p, p) ⦄ := by
  have hl : (nats b.val).length = b.length := nats_length _
  have hb : b.length = b.val.length := rfl
  have big := usize_big
  have iff : ∀ ps, Bundles H.part (nats b.val) (nats signed.val) (parties readers) most.val ps ↔
      Fields (nats b.val) ps ∧ List.Forall₂ (Named H (nats signed.val) most.val) (below readers 129) ps := fun ps => by
    rw [Bundles, sort_parties]; rfl
  simp only [iff]
  unfold posts.unbundle
  simp only [lift, bind_tc_ok]
  have c128 : (UScalar.cast .U16 varve.setup.MAX_PARTIES).val = 128 := by
    unfold varve.setup.MAX_PARTIES; simp
  step as ⟨i1, h1⟩
  set I : ℕ → alloc.vec.Vec (Array U8 48#usize × Slice U8) × Usize × Bool → Prop := fun k x =>
    x.1.length ≤ k ∧ (x.2.2 = true → x.2.1.val ≤ b.length ∧ ∃ ps, (∀ p ∈ ps, Short p) ∧
      List.Forall₂ (Named H (nats signed.val) most.val) (below readers k) ps ∧
      (x.1.val.map fun x => (dig x.1, nats x.2.val)) = ps.map (fun p => (H.part p, p)) ∧
      nats b.val = ps.flatMap frame ++ (nats b.val).drop x.2.1.val) ∧
    (x.2.2 = false → ∀ ps, Fields (nats b.val) ps →
      ¬ List.Forall₂ (Named H (nats signed.val) most.val) (below readers 129) ps) with hI
  refine spec_bind (?_ : _ ⦃ x => I 129 x ⦄) ?_
  · unfold posts.unbundle_loop
    refine span_loop steps16 _ I _ _ _ _ ⟨by simp, fun _ => ⟨by simp, [], by simp, by simp [below], by simp, by simp⟩, by simp⟩ ?_ ?_
    · rintro j it it' ⟨parts, a, valid⟩ j1 j2 e ⟨k1, k2, k3⟩
      have j1 : 1 ≤ j.val := j1
      dsimp only at k1 k2 k3 ⊢
      unfold posts.unbundle_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      rcases valid with _ | _
      · simp only [Bool.false_eq_true, if_false, spec_ok]
        exact .inl ⟨_, rfl, by dsimp only; omega, by simp, k3⟩
      obtain ⟨k2, ps, p1, p2, p3, p4⟩ := k2 rfl
      simp only [if_true]
      apply spec_bind (only_spec j j1 (by omega))
      intro bit hbit
      simp only [lift, bind_tc_ok]
      have hand : (readers &&& bit) != 0#u128 ↔ readers.val.testBit (j.val - 1) := by
        rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and, hbit, Nat.and_two_pow]
        cases readers.val.testBit (j.val - 1) <;> simp
      split
      swap
      · rename_i c
        simp only [spec_ok]
        refine .inl ⟨_, rfl, by dsimp only; omega, fun _ => ⟨k2, ps, p1, ?_, p3, p4⟩, by simp⟩
        rwa [below_succ _ j1, if_neg (hand.not.1 c), List.append_nil]
      rename_i c
      have bs := below_succ readers j1
      rw [if_pos (hand.1 c)] at bs
      simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
      apply spec_bind (owed_spec hH b a signed j j1 most)
      rintro o (⟨rfl, hn⟩ | ⟨e', d, rfl, he, hd, hn⟩)
      · simp only [spec_ok]
        refine .inl ⟨_, rfl, by dsimp only; omega, by simp, fun _ qs q1 q2 => ?_⟩
        obtain ⟨qs', rfl, q3⟩ := cancel p1 q1.1 (p4.symm.trans q1.2)
        obtain ⟨l, el⟩ := below_prefix readers (show j.val + 1 ≤ 129 by omega)
        rw [el, bs, List.append_assoc] at q2
        have q4 := List.forall₂_drop (below readers j.val).length q2
        rw [List.drop_left, p2.length_eq, List.drop_left] at q4
        rcases qs' with _ | ⟨q, qs'⟩
        · cases q4
        · exact hn q _ (q1.1 q (by simp)) q3 (List.forall₂_cons.1 q4).1
      obtain ⟨e1, e2, e3, e4, e5⟩ := id he
      dsimp only
      step as ⟨i2, h2⟩
      apply spec_bind (slice_spec b i2 e' (by omega) (by omega))
      intro s hs
      step as ⟨v, hv⟩
      refine .inl ⟨_, rfl, by simp only [alloc.vec.Vec.length, hv, List.length_append, List.length_singleton] at *; omega,
        fun _ => ⟨by dsimp only; omega, ps ++ [within (nats b.val) (a.val + 4, e'.val)], fun p hp => ?_, ?_, ?_, ?_⟩, by simp⟩
      · rcases List.mem_append.1 hp with c | c
        · exact p1 p c
        · rw [List.mem_singleton.1 c]; exact e3
      · rw [bs]; exact List.rel_append p2 (.cons hn .nil)
      · simp only [hv, List.map_append, p3, List.map_singleton, hd, hs, h2]
      · dsimp only
        rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc, ← e5]; exact p4
    · rintro it it' ⟨parts, a, valid⟩ e h
      dsimp only
      unfold posts.unbundle_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [show max (1#u16 : U16).val i1.val = 129 by scalar_tac] at h⟩
  rintro ⟨parts, a, valid⟩ ⟨-, k2, k3⟩
  dsimp only at k2 k3
  simp only [uncurry_apply_pair]
  rcases valid with _ | _
  · simp only [Bool.false_eq_true, if_false, spec_ok]
    exact fun l => ⟨nofun, fun ⟨ps, a1, a2, _⟩ => absurd a2 (k3 rfl ps a1)⟩
  obtain ⟨k2, ps, p1, p2, p3, p4⟩ := k2 rfl
  simp only [if_true, bytes.bytes.Bytes.len, bind_tc_ok]
  split
  · rename_i c
    have c : a.val = b.val.length := by rw [c]; simp
    have f : Fields (nats b.val) ps :=
      ⟨p1, by rwa [List.drop_of_length_le (by omega), List.append_nil] at p4⟩
    simp only [spec_ok, Option.map_some, p3, Option.some.injEq]
    exact fun l => ⟨fun e => ⟨ps, f, p2, e.symm⟩, fun ⟨qs, a1, _, e⟩ => by rw [e, fields_inj f a1]⟩
  · rename_i c
    have c : a.val ≠ b.val.length := fun h => c (UScalar.eq_of_val_eq (by simpa using h))
    simp only [spec_ok]
    refine fun l => ⟨nofun, fun ⟨qs, a1, a2, _⟩ => ?_⟩
    obtain ⟨qs', rfl, q3⟩ := cancel p1 a1.1 (p4.symm.trans a1.2)
    have := a2.length_eq
    rw [p2.length_eq, List.length_append] at this
    rw [List.length_eq_zero_iff.1 (show qs'.length = 0 by omega)] at q3
    have := congrArg List.length q3
    simp only [List.length_drop, List.flatMap_nil, List.length_nil] at this
    omega

end Posts
open Posts

theorem posts_claim [chain_prepared.Ext] : Posts := fun hw =>
  ⟨fun _ _ _ _ _ => splits_inj, split_spec, fun st p b hs => fits_spec hw st p b hs, part_spec, body_spec, bundle_spec hw,
    fun _ hH => unbundle_spec hH, store_spec hw, unstore_spec, fun _ hO => ⟨hO.1, hO.2.1⟩⟩

end Refine.ChainBoard.Proof
