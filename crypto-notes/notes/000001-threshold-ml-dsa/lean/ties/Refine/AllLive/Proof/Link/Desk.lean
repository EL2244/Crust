import Refine.AllLive.Proof.Link.Deal
/-! # link.rs: the coordinator -/
noncomputable section
namespace AllLive.Tie.Link
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer rows H)
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O) {r : Row} (hr : r ∈ rows)
  {s : link.Session} {rec : Record r} {d : Desk r} {g : group.Group}

omit X in
theorem own (c : Called φ O (links φ O) (IsDesk φ O) r s rec d g) (e : dig g.gid = d.gid) : IsGroup φ O g rec :=
  c.2.elim (·.1) fun ⟨_, _, _, h, n⟩ => (n (h.gid.symm.trans e)).elim
include hr in
/-- The test on the turn and the heads, which the three steps on replies share. -/
theorem replies_spec (c : Called φ O (links φ O) (IsDesk φ O) r s rec d g) (k : U8) (hk : k.val ≤ 3) (vs) :
    link.Session.replies s g k vs ⦃ res => if ¬ (dig g.gid = d.gid ∧ d.stage = k.val + 1 ∧ vs.length = r.N) then res = .Err .Refused else
      if ¬ Under (dig s.session) k.val (bytes s.list.val) vs then res = .Err .Nobody else ∃ w, res = .Ok w ∧ Stripped vs w.deref ⦄ := by
  have n25 := (tame hr).sizes
  unfold link.Session.replies
  step as ⟨i, ei⟩
  refine spec_bind (ready_spec _ _ _ _) fun y hy => ?_
  rw [c.1.stage, c.1.gid.1, ei] at hy
  by_cases ready : dig g.gid = d.gid ∧ d.stage = k.val + 1 ∧ vs.length = r.N
  · rw [if_pos ⟨ready.2.1, ready.1.symm, by rw [(own c ready.1).row.n, ← ready.2.2]; simp⟩] at hy
    simp only [hy, try_ok, bind_tc_ok, if_neg (not_not.2 ready), ite_not]
    exact spec_mono (bodies_spec _ k _ vs (ready.2.2.trans_le (by omega))) fun res h => by rwa [deref_val] at h
  · rw [if_neg fun h => ready ⟨h.2.1.symm, h.1, by rw [← (own c h.2.1.symm).row.n, ← h.2.2]; simp⟩] at hy
    simp only [hy, try_err, passed_on, bind_tc_ok, if_pos ready, spec_ok]
include hX hr
theorem revealed_heads (c : Called φ O (links φ O) (IsDesk φ O) r s rec d g) (vs) : s.revealed g vs ⦃ y =>
    Turn s (dig g.gid = d.gid ∧ d.stage = 2 ∧ vs.length = r.N) 1 vs (s.inner.revealed g) y fun v s' =>
      ∃ z, y = (.Ok z, { s with inner := s', step := 2#u8 }) ∧ bytes z.val = short (dig s.session) 2 ++ bytes v.val ⦄ := by
  have n25 := (tame hr).sizes
  unfold link.Session.revealed link.REVEAL link.FLAG Turn
  refine spec_bind (replies_spec hr c 1#u8 (by decide) vs) fun res h => ?_
  rw [show (1#u8 : U8).val = 1 from rfl] at h
  split_ifs at h ⊢ with c1 c2 <;> try (simp only [h, try_err, passed_on, bind_tc_ok, spec_ok]; done)
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨⟨res, s'⟩, e, h⟩ := spec_imp_exists (desk_revealed_claim hX r hr _ rec d g c.1 (own c c1.1) w.deref)
  rcases res with v | n <;> simp only [e, try_ok, try_err, passed_on, bind_tc_ok, lift, uncurry_apply_pair]
  swap
  · exact (spec_ok _).2 ⟨_, _, _, hw, e, rfl⟩
  refine asked _ 2#u8 (by decide) fun t lt et => spec_bind (joined_spec t _ lt ?_) fun z hz =>
    (spec_ok _).2 ⟨_, _, _, hw, e, z, rfl, by rw [hz, et, deref_val]; rfl⟩
  split_ifs at h
  · exact (not_refused h.1).elim
  split at h
  · exact (not_refused h.1).elim
  dsimp only at h
  split at h
  · exact (not_refused h.1).elim
  rw [deref_val, ← bytes_length, given h.1, seedsBytes, each_length]; omega
theorem flagged_heads (c : Called φ O (links φ O) (IsDesk φ O) r s rec d g) (vs) : s.flagged g vs ⦃ y =>
    Turn s (dig g.gid = d.gid ∧ d.stage = 3 ∧ vs.length = r.N) 2 vs (s.inner.flagged g) y fun
      | none, s' => y = (.Ok none, { s with inner := s', step := 3#u8 })
      | some l, s' => ∃ z, y = (.Ok (some z), { s with inner := s', step := 3#u8, list := l }) ∧
        bytes z.val = short (dig s.session) 3 ++ bytes l.val ⦄ := by
  unfold link.Session.flagged link.RESPOND link.FLAG Turn
  refine spec_bind (replies_spec hr c 2#u8 (by decide) vs) fun res h => ?_
  rw [show (2#u8 : U8).val = 2 from rfl] at h
  split_ifs at h ⊢ with c1 c2 <;> try (simp only [h, try_err, passed_on, bind_tc_ok, spec_ok]; done)
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨⟨res, s'⟩, e, h⟩ := spec_imp_exists (desk_flagged_claim hX r hr _ rec d g c.1 (own c c1.1) w.deref)
  rcases res with (_ | v) | n <;> simp only [e, try_ok, try_err, passed_on, bind_tc_ok, lift, uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨_, _, _, hw, e, rfl⟩
  swap
  · exact (spec_ok _).2 ⟨_, _, _, hw, e, rfl⟩
  refine asked _ 3#u8 (by decide) fun t lt et => spec_bind (joined_spec t _ lt ?_) fun z hz =>
    (spec_ok _).2 ⟨_, _, _, hw, e, z, rfl, by rw [hz, et, deref_val]; rfl⟩
  split_ifs at h
  · exact (not_refused h.1).elim
  split at h
  · exact (not_refused h.1).elim
  have h := given h.1
  dsimp only [Option.map_some] at h
  split_ifs at h
  rw [deref_val, ← bytes_length, Option.some.inj h, wantBytesList, List.length_flatMap]
  simp [le16, askedOf]; omega
omit hX in
theorem responded_heads (c : Called φ O (links φ O) (IsDesk φ O) r s rec d g) (vs) : s.responded g vs ⦃ y =>
    Turn s (dig g.gid = d.gid ∧ d.stage = 4 ∧ vs.length = r.N) 3 vs (s.inner.responded g) y fun v s' => y = (.Ok v, { s with inner := s' }) ⦄ := by
  unfold link.Session.responded link.RESPOND Turn
  refine spec_bind (replies_spec hr c 3#u8 (by decide) vs) fun res h => ?_
  rw [show (3#u8 : U8).val = 3 from rfl] at h
  split_ifs at h ⊢ with c1 c2 <;> try (simp only [h, try_err, passed_on, bind_tc_ok, spec_ok]; done)
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨⟨res, s'⟩, e, -⟩ := spec_imp_exists (desk_responded_claim r hr _ rec d g c.1 (own c c1.1) w.deref)
  simp only [e, try_ok, bind_tc_ok, uncurry_apply_pair]
  exact (spec_ok _).2 ⟨_, _, _, hw, e, by cases res <;> rfl⟩
theorem reveal_desk (c : Called φ O (links φ O) (IsDesk φ O) r s rec d g) (ctx msg) : s.reveal g ctx msg ⦃ y =>
    ∃ res s', s.inner.reveal g ctx msg = ok (res, s') ∧ match res with
    | .Err e => y = (.Err e, { s with inner := s' })
    | .Ok v => ∃ z a, y = (.Ok z, { s with inner := s', session := a, step := 1#u8 }) ∧ bytes z.val = short (dig a) 1 ++ bytes v.val ∧
      dig a = run (κ := φ) O (H (.session d.gid (muOf φ O rec (bytes ctx.val) (bytes msg.val)) d.cms d.sum) : AllLive.Code r φ.kem Dig) ⦄ := by
  have t := tame hr
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 192 t.bits.2) t.K.2
  have n25 := t.sizes
  obtain ⟨⟨res, s'⟩, e, h⟩ := spec_imp_exists (show s.inner.reveal g ctx msg ⦃ y => ∀ v, y.1 = .Ok v → dig g.gid = d.gid ∧
      bytes v.val = revealBytes d.cms d.sum ∧ IsDesk φ O r y.2 rec { d with stage := 2, mu := muOf φ O rec (bytes ctx.val) (bytes msg.val) } ⦄ by
    rcases c.2 with ⟨hg, same⟩ | ⟨r', hr', rec', hg, other⟩
    · refine spec_mono (desk_reveal_claim hX r hr _ rec d g c.1 hg ctx msg) fun y h v ev => ?_
      split_ifs at h
      · exact (not_refused (ev ▸ h.1)).elim
      · rw [ev] at h; exact have k := given h.1; ⟨same, k, h.2⟩
    · exact spec_mono (desk_foreign_claim r hr _ rec d c.1 r' hr' g rec' hg other ctx msg (alloc.vec.Vec.new _).deref).1 fun y h v ev =>
        (not_refused (ev ▸ h.1)).elim)
  unfold link.Session.reveal link.REVEAL
  rcases res with v | n <;> simp only [e, try_ok, try_err, passed_on, bind_tc_ok, lift, uncurry_apply_pair]
  swap
  · exact (spec_ok _).2 ⟨_, _, rfl, rfl⟩
  obtain ⟨same, ev, hd⟩ := h v rfl
  refine spec_bind (hX.session _ _ _ _ ?_ ?_) fun a ha => asked a 1#u8 (by decide) fun t lt et => spec_bind (joined_spec t _ lt ?_) fun z hz =>
    (spec_ok _).2 ⟨_, _, rfl, z, a, rfl, by rw [hz, et, deref_val]; rfl, ?_⟩
  · rw [Slice.length, deref_val, ← bytes_length, hd.digests, each_length]; omega
  · rw [Slice.length, deref_val, ← bytes_length, hd.sum, wrapsBytes_length]; omega
  · rw [deref_val, ← bytes_length, ev, revealBytes, List.length_append, each_length, wrapsBytes_length]; omega
  · rw [dig_first ha, deref_val, deref_val, hd.digests, hd.sum, hd.mu, ← bs_dig, same]; rfl
omit hX in
theorem committed_heads (hg : IsGroup φ O g rec) (req) (vs : Slice (alloc.vec.Vec U8)) : link.Session.committed g req vs ⦃ out =>
    if vs.length ≠ r.N then out = .Err .Refused else if ¬ Under (gidOf φ O rec) 0 (bytes req.val) vs then out = .Err .Nobody else
    ∃ ws, Stripped vs ws ∧ After (coordinator.Session.committed g ws) out fun s =>
      Gives out fun z => z.inner = s ∧ dig z.session = 0 ∧ z.step = 0#u8 ∧ z.list.val = [] ⦄ := by
  have n25 := (tame hr).sizes
  unfold link.Session.committed link.COMMIT
  refine spec_bind (parties_row hg.row) fun n hn => ?_
  split
  · exact (spec_ok _).2 ((if_pos (show vs.length ≠ r.N by scalar_tac)).mpr rfl)
  have len : vs.length = r.N := by scalar_tac
  simp only [if_neg (not_not.2 len), lift, bind_tc_ok, ite_not]
  refine spec_bind (bodies_spec _ _ _ vs (len.trans_le (by omega))) fun res h => ?_
  rw [show (0#u8 : U8).val = 0 from rfl, to_slice_val, hg.gid] at h
  split_ifs at h ⊢
  swap
  · simp only [h, try_err, passed_on, bind_tc_ok, spec_ok]
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨res, e, -⟩ := spec_imp_exists (desk_committed_claim r hr g rec hg w.deref)
  rcases res with v | n <;> simp only [e, try_ok, try_err, passed_on, bind_tc_ok]
  · refine (spec_ok _).2 ⟨_, hw, _, e, _, rfl, rfl, funext fun i => ?_, rfl, rfl⟩
    show (bytes (Std.Array.repeat 64#usize 0#u8).val).getD i.val 0 = 0
    rw [Std.Array.repeat_val, bytes, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · exact (spec_ok _).2 ⟨_, hw, _, e, rfl⟩
omit hr in
theorem desk_heads : DeskHeads φ O (links φ O) (IsDesk φ O) where
  tests := by
    refine ⟨fun g req j v => ?_, fun s j v => ?_, fun _ => rfl, fun _ _ _ _ _ _ h hg => hg.gid.trans h.gid.2.symm⟩
    · unfold link.Session.commits link.COMMIT
      simp only [lift, bind_tc_ok]
      exact spec_bind (reply_spec _ _ _ _) fun a ha => starts (to_slice_val req ▸ ha) v
    · unfold link.Session.answers
      simp only [lift, bind_tc_ok]
      exact spec_bind (reply_spec _ _ _ _) fun a ha => starts (deref_val s.list ▸ ha) v
  committed _ hr _ _ hg := committed_heads hr hg
  reveal _ hr _ _ _ _ c := reveal_desk hX hr c
  revealed _ hr _ _ _ _ c := revealed_heads hX hr c
  flagged _ hr _ _ _ _ c := flagged_heads hX hr c
  responded _ hr _ _ _ _ c := responded_heads hr c
omit X hX hr in
theorem wraps_calls : Wraps := fun φ O _ h =>
  ⟨links φ O, IsDesk φ O, ⟨claims h, desk_claims h, reads h⟩, party_heads h, desk_heads h⟩
end AllLive.Tie.Link
