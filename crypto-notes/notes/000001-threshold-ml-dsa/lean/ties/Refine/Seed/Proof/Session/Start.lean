import Refine.Seed.Proof.Session.Named
import Refine.Seed.Proof.Session.Bridge

/-! # A new member, its join, and the aborts before it -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

variable [varve.Ext] {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member}

omit [varve.Ext] in
theorem spent_is : source.Source.spent ⦃ s => sourceOf s = 0 ⦄ := by
  unfold source.Source.spent source.Source.new
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact ret (by rw [sourceOf, key_zero, dig_zero]; rfl)

theorem phase_seed_is (hH : CallsAre H) (s : source.Source) (me : U16) (sid : Std.Array U8 48#usize) (ho : s.owner.val < 256) :
    session.phase_seed s me sid ⦃ t =>
      sourceOf t = (H.drawKey (sourceOf s).1 (sourceOf s).2.1 (sourceOf s).2.2 7 0, me.val, dig sid) ⦄ := by
  unfold session.phase_seed source.Source.new
  (try dsimp only); refine spec_bind (source_key_spec H hH s 7#u8 0#u16 ho) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact ret (congrArg (·, me.val, dig sid) hz)

theorem signer_is (hH : CallsAre H) (s : source.Source) (ho : s.owner.val < 256) :
    count.signer s ⦃ o => o.map (fun y => (y.1, nats y.2.val)) =
      H.phasePair (H.drawKey (sourceOf s).1 (sourceOf s).2.1 (sourceOf s).2.2 6 0) ⦄ := by
  unfold count.signer
  (try dsimp only); refine spec_bind (source_key_spec H hH s 6#u8 0#u16 ho) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact spec_mono (CallsAre.phasePair_is hH _) fun o h => by rw [h, hz]; rfl

omit [varve.Ext] in
theorem capsules_nil {t : _root_.Seed.Session.Table (model st) (Dig × Finset F) (List ℕ)} (h : t.listed = ∅) :
    capsuleBytes t = [] := by
  rw [capsuleBytes, h, rising_empty]; exact List.flatMap_eq_nil_iff.2 fun _ _ => rfl

theorem new : New := by
  intro H st id me fresh hH hme
  unfold session.Member.new session.Member.start session.process_seed wire.wipe_stack source.Source.new setup.Keyring.new
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  simp only [bind_assoc]
  (try dsimp only); refine spec_bind (CallsAre.process_is hH _ _ _ _) ?_; rintro a ha
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (source_key_spec H hH _ 3#u8 0#u16 (by show me.val < 256; omega)) ?_; rintro z hz
  (try dsimp only); refine spec_bind spent_is ?_; rintro s hs
  rw [cast8' _ (by omega)] at ha
  have e : members (env H st ⟨me.val, key id.own, key a⟩) {} = ∅ := by simp [members, dom]
  have e' : dom (p := model st) () ({} : Member (model st) (types st)).files = ∅ := by simp [dom]
  rw [← ha]
  refine ret ⟨rfl, rfl, rfl, rfl, hs, ⟨congrArg (·, me.val, dig st.sid) hz, rfl, by simp [roster, present, octets, nats]⟩, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
    (if_neg (by simp [number])).mpr rfl, rfl⟩
  · rw [RingIs, e, rising_empty]; exact ⟨rfl, rfl⟩
  · exact (capsules_nil e').symm
  · simp [e', rising_empty, number]

/-- The join: the keys of the session, and the post if they can be made. -/
theorem join_calls (hH : CallsAre H) (hL : Laws H) (hs : sourceOf r.seed = (π.seed, π.me, dig st.sid)) (hm : r.me.val = π.me)
    (lt : π.me < 256) (P : core.result.Result (alloc.vec.Vec U8) Abort × session.Member → Prop)
    (h1 : phaseKeys H st π = none → ∀ s, P (.Err .TooFew, { r with signer := s }))
    (h2 : ∀ s vk (v : alloc.vec.Vec U8) (e : Slice (alloc.vec.Vec U8)), phaseKeys H st π = some (s, vk) →
      octets v = H.kemKey (env H st π).seed ++ vk → v.val.length ≤ 2 ^ 20 → e.val = [] →
      session.Member.post { r with join := v, signer := some s } id .Join st.sid v.slice e ⦃ P ⦄) :
    session.Member.impl.join r st id ⦃ P ⦄ := by
  have big := usize_big
  have ho : r.seed.owner.val = π.me := congrArg (·.2.1) hs
  unfold session.Member.impl.join count.kem_seed
  (try dsimp only); refine spec_bind (source_wide_spec H hH r.seed 0#u8 0#u16 (by omega)) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (CallsAre.kemKey_is hH _) ?_; rintro body hb
  have eb : nats body.val = H.kemKey (env H st π).seed := by
    rw [hb, hz]
    exact congrArg (fun s : Key × ℕ × Dig => H.kemKey (H.drawWide s.1 s.2.1 s.2.2 0 0)) hs
  have lb : body.val.length = 1568 := by rw [← Rust.nats_length, eb]; exact (hL.1 _).1
  (try dsimp only); refine spec_bind (signer_is hH r.seed (by omega)) ?_; rintro o ho'
  rw [hs] at ho'
  unfold phaseKeys at h1 h2
  rw [← ho'] at h1 h2
  rcases o with _ | ⟨s, k⟩
  · simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret (h1 rfl r.signer)
  have lk : k.val.length = 2592 := by rw [← Rust.nats_length]; exact hL.2.2.1 _ _ ho'.symm
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (extend_spec body _ (by simp; omega)) ?_; rintro b1 hb1
  split
  · rename_i c
    have c : st.plan.count.val ≠ 0 := by scalar_tac
    simp only [Option.map_some, Option.bind_some, if_neg c] at h1 h2
    (try dsimp only); refine spec_bind (phase_seed_is hH r.seed r.me st.sid (by omega)) ?_; rintro s1 hs1
    rw [hs, hm] at hs1
    (try dsimp only); refine spec_bind (signer_is hH s1 (by rw [show s1.owner.val = π.me from congrArg (·.2.1) hs1]; exact lt)) ?_; rintro o1 ho1
    rw [hs1] at ho1
    unfold phaseSeed at h1 h2
    rw [← ho1] at h1 h2
    rcases o1 with _ | ⟨s', k'⟩
    · simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret (h1 rfl _)
    have lk' : k'.val.length = 2592 := by rw [← Rust.nats_length]; exact hL.2.2.1 _ _ ho1.symm
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (extend_spec b1 _ (by simp [hb1]; omega)) ?_; rintro b2 hb2
    rw [vec_clone]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact h2 s _ b2 _ rfl (by rw [octets, hb2, hb1, nats_append, nats_append, eb, List.append_assoc]; rfl)
      (by simp [hb2, hb1]; omega) no_parts
  · rename_i c
    have c : st.plan.count.val = 0 := by scalar_tac
    simp only [Option.map_some, Option.bind_some, if_pos c] at h1 h2
    rw [vec_clone]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact h2 s _ b1 _ rfl (by rw [octets, hb1, nats_append, eb]; rfl) (by simp [hb1]; omega) no_parts

theorem join_step {x} (w : World H st π id signer m r) (hl : m.last = none) :
    session.Member.impl.join r st id ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨vk, hk⟩ := w.keys
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  simp only [hl, number] at h2 h3 h4 h5 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have ev : (env H st π).vk = vk := by simp [env, hk]
  refine join_calls w.calls w.laws h4 h1 (h1 ▸ w.me_lt) _ (by simp [hk]) fun s vk' v e a1 a2 a3 a4 => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans a1))
  have en : next H st π m x = some ({ m with last := some .join }, .sid (), .join (H.kemKey (env H st π).seed) (env H st π).vk,
    fun _ => none, fun _ => none) := by unfold next _root_.Seed.Session.round; rw [hl]; rfl
  refine spec_mono (w.post _ _ _ .Join st.sid _ e rfl rfl (by simp) rfl rfl (by rw [← ev] at a2; exact a2) (by rw [a4]; rfl)
    (by simp; omega) (by simp [a4]) (by simp [a4])) fun o ⟨b1, b2⟩ => outcome_some en ?_ b2
  rw [b1]
  exact ⟨h1, rfl, rfl, h4, h5, h6, ev ▸ a2, by simp [hk, number], h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

theorem stops : Stops := by
  intro H st π id r b hH hL
  refine ⟨fun hr hk hh => ?_, fun hl hm => ?_⟩
  · obtain ⟨h1, h2, -, h4, -, h6, -⟩ := hh
    have hl : r.last = none := by
      rcases e : r.last with _ | s
      · rfl
      · rw [e] at h2; cases s <;> cases h2
    unfold session.Member.step
    rw [name_test, if_pos (decide_eq_true h6.2.1)]
    simp only [hl]
    exact join_calls (π := π) hH hL h4 h1 (by have := hr.2.2.2.2.2.2.1; have := hr.2.1.2.1; omega) _
      (fun _ _ => ⟨rfl, hl⟩) fun s vk v e a => by simp [hk] at a
  · obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 hl
    have rd : ∀ k c t, log.read st.n k c t r.me b = ok (.Err .Order) := fun k c t => by
      have := castSize r.me
      unfold log.read
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      split
      · rfl
      · rw [if_pos (by scalar_tac)]
    unfold session.Member.step session.Member.posts
    rw [name_test]
    by_cases c : r.sid = st.sid
    swap
    · rw [if_neg (by simpa using c)]; exact ret rfl
    rw [if_pos (decide_eq_true c)]
    simp only [bind_tc_ok, e, step_eq, rd]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    simp only [ite_self]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret rfl

end Refine.Seed.Session.Proof
