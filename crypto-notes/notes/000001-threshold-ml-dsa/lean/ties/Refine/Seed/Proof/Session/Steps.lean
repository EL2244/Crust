import Refine.Seed.Proof.Session.Count
import Refine.Seed.Proof.Session.Gather
import Refine.Seed.Proof.Session.Show
import Refine.Seed.Proof.Session.Ends
import Refine.Seed.Proof.Session.Reads
import Refine.Seed.Proof.Session.Params

/-! # One round -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

/-- Round, from what holds of each reached state. -/
theorem round_inv [varve.Ext] {H st π id signer m r} (b : Slice U8) (w : World H st π id signer m r) :
    session.Member.step r st id b ⦃ o => Clashes H st π m r (nats b.val) ∨ match delivered H st π m r (nats b.val) with
    | none => o = (.Err .Malformed, r)
    | some x => Outcome H st π id signer m r x o ⦄ := by
  have hH := w.calls
  have hr := w.ready
  have hh := w.holds
  have a1 := (setup_sizes w.ok).1
  obtain ⟨m1, m2, m3⟩ := w.me
  have h2 := hh.2.1
  unfold session.Member.step delivered
  rw [name_test, if_pos (decide_eq_true hh.2.2.2.2.2.1.2.1)]
  rcases e : r.last with _ | s
  · rw [e] at h2
    have hl : m.last = none := by rcases hl : m.last with _ | t; rfl; rw [hl] at h2; cases t <;> cases h2
    rw [if_pos (show number m.last = 0 from h2.symm)]
    exact spec_mono (join_step w hl) fun o ho => .inr ho
  rw [e] at h2
  have n0 : number m.last ≠ 0 := by rw [← h2]; cases s <;> simp [stepNumber]
  have ks : (if number m.last = 1 then st.keys else r.keys) = if s = .Join then st.keys else r.keys := by
    rw [← h2]; cases s <;> simp [stepNumber]
  have ko : Log.KeysOk (if s = .Join then st.keys else r.keys) := by
    split
    · exact hr.2.2.1
    · have := hh.2.2.2.2.2.2.2.2.1
      have l1 := congrArg List.length this.1
      have l2 := congrArg List.length this.2
      simp only [words, Rust.nats_length, List.length_map] at l1 l2
      refine ⟨l1.trans l2.symm, fun k hk => ?_⟩
      rw [this.2] at hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hj
      obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hz
      exact w.laws.2.2.2.2.2 _ _ hx
  have rd : session.Member.posts r st s b = log.read st.n (if s = .Join then st.keys else r.keys) r.context
      (IScalar.hcast .U8 (read_discriminant s : Isize)) r.me b := by
    unfold session.Member.posts
    simp only [step_eq]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    by_cases c : s = .Join <;> simp [c]
  simp only [rd]
  (try dsimp only); refine spec_bind ((log_claim.2.1.2.2.2.1 H.toCalls st.n _ r.context _ r.me b (CallsAre.log_is hH) ko).2 (by omega)) ?_; rintro o ⟨ho, hw⟩
  rw [if_pos (by omega), step8, h2, m1] at ho
  rw [if_neg n0, ks]
  cases hp : Log.posts H.toCalls st.n.val (if s = .Join then st.keys else r.keys) (dig r.context) (number m.last) π.me
    (nats b.val) with
  | none =>
    rw [hp] at ho
    rcases o with v | a
    · cases ho
    · obtain rfl := Sum.inr.inj ho
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      exact ret (.inr rfl)
  | some ps =>
    rw [hp] at ho
    rcases o with v | a
    swap
    · cases ho
    obtain rfl := Sum.inl.inj ho
    obtain ⟨h, fit⟩ := reads_of hp a1 (hw v rfl)
    have cl : number m.last = 2 ∨ number m.last = 8 → ¬ Fits H π.me (Log.inbox (nats b.val) (v.val.map Log.posted)) →
        Clashes H st π m r (nats b.val) := fun c k =>
      ⟨c, _, by rw [delivered, if_neg n0, ks, hp]; rfl, fit.resolve_left k⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    rcases hl : m.last with _ | t
    · rw [hl] at n0; exact absurd rfl n0
    rw [hl] at h2 h cl
    cases s <;> cases t <;> (try cases h2) <;> simp only [reduceCtorEq, if_true, if_false] at h
    · exact spec_mono (deal_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · exact spec_mono (state_step w hl (ps := v.slice) h) fun o ho => (Classical.em _).elim (fun c => .inr (ho c)) fun c => .inl (cl (.inl rfl) c)
    · exact spec_mono (answer_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · exact spec_mono (settle_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · exact spec_mono (echo_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · exact spec_mono (coin_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · exact spec_mono (spread_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · exact spec_mono (gather_step w hl (ps := v.slice) h) fun o ho => (Classical.em _).elim (fun c => .inr (ho c)) fun c => .inl (cl (.inr rfl) c)
    · exact spec_mono (show_step w hl (ps := v.slice) h) fun o ho => .inr ho
    · have := outcome_none (id := id) (signer := signer) (r := r) (x := Log.inbox (nats b.val) (v.val.map Log.posted))
        (show next H st π m _ = none by unfold next _root_.Seed.Session.round; rw [hl])
      rw [refusal, hl] at this
      exact ret (.inr this)

theorem round [varve.Ext] : Round := fun _ _ _ _ _ _ b _ vk hH hL hr hk hm hh =>
  round_inv b ⟨hH, hL, hr, ⟨vk, hk⟩, Reached.inv hm, hh⟩

end Refine.Seed.Session.Proof
