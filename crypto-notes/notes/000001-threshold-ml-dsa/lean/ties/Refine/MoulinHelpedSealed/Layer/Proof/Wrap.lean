import Refine.MoulinHelpedSealed.Layer.Proof.Close
/-! # The wrappers around the inner sessions -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem go_on {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Outcome T) = ok (.Continue v) := rfl
theorem go_off {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : Outcome T) = ok (.Break (.Err a)) := rfl
theorem go_back (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {b} (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, (bind_tc_ok ..).symm.trans h⟩
  | div => have := congrArg Result.match ((bind_tc_div ..).symm.trans h); simp at this
  | vis e k => have := congrArg Result.match ((bind_tc_vis ..).symm.trans h); simp at this
theorem vec_ext {a b : Octets} (h : bytes a.val = bytes b.val) : a = b := alloc.vec.Vec.ext _ _ (bytes_injective h)
theorem Tested.le {due y inner list} (h : Tested R i keys hedge due y (.inr (inner, list))) : inner.length ≤ y.length := by
  generalize e : (Sum.inr (inner, list) : Abort ⊕ (Bytes × Bytes)) = o at h
  cases h with
  | short => cases e
  | long w =>
    split_ifs at e
    cases e
    rw [w.whole]; simp
theorem Waits.spent {y due} (h : Waits y due) : Waits { y with due := alloc.vec.Vec.new U8 } none := ⟨h.1, rfl⟩
theorem cut_eq {incoming cut : Slice U8} {inner : Bytes} (c : Cuts incoming cut inner) (h : inner.length ≤ incoming.val.length) {n : Usize} (e : n.val = inner.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) incoming { «end» := n } = ok cut := by
  have : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) incoming { «end» := n } ⦃ r => r = cut ⦄ := by
    step as ⟨s, hs⟩
    exact Slice.ext _ _ (by rw [c, ← e]; simpa [List.slice] using hs)
  obtain ⟨_, u, rfl⟩ := spec_imp_exists this
  exact u
section
variable (L : LayerClaim R i keys hedge) {y : sealed.party.Layer} {due} {incoming : Slice U8} (S : Seated R ch olds news i keys) (hl : R.listed = olds ++ news) (W : Waits y due)
include L S hl W
theorem take_err {a} (T : Tested R i keys hedge due (bytes incoming.val) (.inl a)) :
    sealed.party.Layer.take (X := R.X.ext) y ch incoming = ok (.Err a, { y with due := alloc.vec.Vec.new U8 }, closed ch) := by
  obtain ⟨⟨r, y', c⟩, e, rfl, rfl, rfl⟩ := spec_imp_exists (L.take ch olds news y due incoming _ S hl W T)
  exact e
theorem take_ok {inner} {tail : Octets} {cut} (T : Tested R i keys hedge due (bytes incoming.val) (.inr (inner, bytes tail.val))) (c : Cuts incoming cut inner) :
    ∃ n, sealed.party.Layer.take (X := R.X.ext) y ch incoming = ok (.Ok n, { y with due := alloc.vec.Vec.new U8 }, { ch with tail := tail }) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) incoming { «end» := n } = ok cut := by
  obtain ⟨⟨r, y', c'⟩, e, rfl, n, t, rfl, hn, rfl, ht⟩ := spec_imp_exists (L.take ch olds news y due incoming _ S hl W T)
  cases vec_ext ht
  exact ⟨n, e, cut_eq c (by simpa using T.le) hn⟩
end
theorem wide_keeps {y y' : sealed.party.Layer} {cut seed} (h : sealed.party.Layer.wide_seed (X := R.X.ext) y ch cut = ok (seed, y')) : y'.on = y.on ∧ y'.due = y.due := by
  unfold sealed.party.Layer.wide_seed at h
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, uncurry_apply_pair] at h
  split_ifs at h
  all_goals
    repeat (obtain ⟨_, -, h⟩ := of_bind h)
    try split_ifs at h
    all_goals
      repeat (obtain ⟨_, -, h⟩ := of_bind h)
      cases Result.ok_injective h; exact ⟨rfl, rfl⟩
theorem rest_seated (S : Seated R ch olds news i keys) {r} (h : ch.rest = ok r) : Seated R r olds news i keys ∧ r.session = ch.session := by
  unfold channel.Channel.rest channel.Channel.new at h
  simp only [group_clone, secret_new, secret_deref, bind_tc_ok] at h
  obtain ⟨v, hv, h⟩ := of_bind h
  obtain ⟨_, e, ev⟩ := spec_imp_exists (to_vec' core.clone.CloneU8 (fun _ => rfl) (alloc.vec.Vec.deref (show Octets from ch.pair_keys)))
  cases Result.ok_injective (e.symm.trans hv)
  cases Result.ok_injective h
  exact ⟨⟨S.rising, S.few, S.old, S.new, S.number, S.me, by rw [← S.keys]; exact congrArg bytes (ev.trans (deref_val _))⟩, rfl⟩

theorem alive (a : Abort) : moulin_majority.require true a = ok (.Ok ()) := rfl
theorem gone (a : Abort) : moulin_majority.require false a = ok (.Err a) := rfl
theorem batch_claim (L : LayerClaim R i keys hedge) {P : Type} (I : prepare.Program P) : BatchClaim R i keys hedge I where
  start share task x s key t drawn q hx hk hb hp ht hd hq := by
    obtain ⟨d, e, h⟩ := spec_imp_exists (L.draw x s task.group.kind false key hx hb hp)
    cases vec_ext (h.trans hd.symm)
    unfold sealed.party.Prepare.start_on
    simp only [hk, e, ht, hq, bind_tc_ok]
    rcases q with ⟨p, m⟩ | a
    · simp only [go_on, bind_tc_ok, uncurry_apply_pair, sealed.party.Layer.new, empty_eq]
      exact (spec_ok _).2 ⟨_, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
    · simp only [go_off, bind_tc_ok, uncurry_apply_pair, go_back]; exact (spec_ok _).2 rfl
  dead s incoming h := by
    unfold sealed.party.Prepare.round
    obtain ⟨p, y, f⟩ := s
    cases h
    simp only [core.mem.replace, uncurry_apply_pair, not_true_eq_false, decide_false, gone, bind_tc_ok, go_off, go_back]
  refuses s olds news due incoming a q f S hl W T hq := by
    unfold sealed.party.Prepare.round
    simp only [core.mem.replace, f, Bool.false_eq_true, not_false_eq_true, decide_true, alive, go_on, prepare.Prepare.channel, bind_tc_ok, uncurry_apply_pair, take_err L S hl W T, core.result.Result.is_err, if_true, close_eq, Std.lift, go_off, go_back]
    erw [hq]
    rcases q with ⟨_, _⟩
    simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, rfl, W.spent, rfl⟩
  passes s olds news due incoming cut inner tail q olds' news' f S hl W T C hq := by
    intro y leaves F
    obtain ⟨n, e, c⟩ := take_ok L S hl W T C
    unfold sealed.party.Prepare.round
    simp only [core.mem.replace, f, not_false_eq_true, decide_true, alive, prepare.Prepare.channel, bind_tc_ok, uncurry_apply_pair, e, core.result.Result.is_err, Bool.false_eq_true, if_false, go_on, c]
    erw [hq]
    rcases q with ⟨(m | ⟨_ | b, m⟩) | a, p⟩ <;> simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back, prepare.Prepare.impl.early]
    · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inl rfl)) W.spent) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, h, rfl⟩
    · exact spec_bind (L.send _ _ _ _ _ true m (F m (.inr rfl)) W.spent) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, h, rfl⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
  last s ch olds news due m F W := by
    unfold sealed.party.Prepare.last
    rw [if_pos W.1]
    exact spec_bind (layer_close F.1 W true m F.2) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨h, rfl, rfl⟩
  handed s tags := by
    unfold sealed.party.Prepare.handed
    simp only [prepare.Prepare.impl.early, bind_tc_ok, uncurry_apply_pair]
  disclose s olds news q rest S on hr hq hm := by
    obtain ⟨S', es⟩ := rest_seated S hr
    unfold sealed.party.Prepare.disclose
    rw [if_pos on]
    split
    · exact (spec_ok _).2 rfl
    simp only [prepare.Prepare.impl.early, bind_tc_ok, uncurry_apply_pair, hr, hq]
    rcases q with _ | m
    · exact try_none rfl ((spec_ok _).2 rfl)
    refine try_some ?_
    simp only [secret_new, secret_deref, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind S'.grouped.size_spec fun n hn => spec_bind (span_spec _ _ (by simp)) fun v hv => ?_
    refine spec_bind (close_spec (hedge := hedge) S' label_failed_tag label_failed_stream _ (S'.grouped.all (by rw [← hn, deref_val]; exact hv)) true _ (by rw [deref_val]; exact hm m rfl)) fun ⟨_, _⟩ h => (spec_ok _).2 ?_
    rw [← es]; exact congrArg some (h.1.trans (by rw [deref_val]))

theorem keying_claim (L : LayerClaim R i keys hedge) : KeyingClaim R i keys hedge where
  keyRefuses s olds news due incoming a S hl W T := by
    unfold sealed.party.KeyGen.round sealed.party.KeyGen.confirm
    simp only [take_err L S hl W T, bind_tc_ok, uncurry_apply_pair, go_off, go_back]
    exact ⟨(spec_ok _).2 ⟨rfl, rfl, W.spent⟩, (spec_ok _).2 rfl⟩
  keyPasses s olds news due incoming cut inner tail S hl W T C := by
    obtain ⟨n, e, c⟩ := take_ok L S hl W T C
    unfold sealed.party.KeyGen.round sealed.party.KeyGen.confirm
    simp only [e, bind_tc_ok, uncurry_apply_pair, go_on, c]
    refine ⟨trivial, fun seed y q hw hq F => ?_⟩
    have W' : Waits y none := let k := wide_keeps hw; ⟨k.1.trans W.1, by rw [k.2]; rfl⟩
    simp only [hw, bind_tc_ok, uncurry_apply_pair, secret_deref, hq]
    rcases q with ⟨(m | ⟨x, m⟩) | a, p⟩ <;> simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back]
    · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inl rfl)) W') fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, h⟩
    · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inr ⟨_, rfl⟩)) W') fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, h⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  moveRefuses s olds news due incoming a S hl W T := by
    unfold sealed.party.Reshare.round sealed.party.Reshare.confirm
    simp only [take_err L S hl W T, bind_tc_ok, uncurry_apply_pair, go_off, go_back]
    exact ⟨(spec_ok _).2 ⟨rfl, rfl, W.spent⟩, (spec_ok _).2 rfl⟩
  movePasses s olds news due incoming cut inner tail S hl W T C := by
    obtain ⟨n, e, c⟩ := take_ok L S hl W T C
    unfold sealed.party.Reshare.round sealed.party.Reshare.confirm
    simp only [e, bind_tc_ok, uncurry_apply_pair, go_on, c]
    refine ⟨trivial, fun q hq F => ?_⟩
    simp only [hq, bind_tc_ok, uncurry_apply_pair]
    rcases q with ⟨(m | ⟨_ | x, m⟩) | a, p⟩ <;> simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back, empty_eq]
    · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inl rfl)) W.spent) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨_, _, rfl, h⟩
    · exact spec_bind (L.send _ _ _ _ _ true m (F m (.inr ⟨_, rfl⟩)) W.spent) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨_, _, rfl, h⟩
    · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inr ⟨_, rfl⟩)) W.spent) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨_, _, rfl, h⟩
    · exact (spec_ok _).2 rfl
end Refine.HelpedLayer
