import Refine.ChainRelay.Proof.HolderSend
/-! Rule 2 in the code. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem remember_spec (h : Rep LI HI C r s) (p : U32) (hp : p.val < s.peers.length)
    (hv : (s.peer p.val).votes.length < 2 ^ 62) (v : core.Vote) :
    core.Relay.remember LI HI r now p v ⦃ x => Rep LI HI C x (Spec.remember C s now.nanos p.val (toVote C v)) ⦄ := by
  have := usize_max h.fixed.words
  have hp' : p.val < r.peers.val.length := by simpa [h.peers] using hp
  have hn := h.keep.2.2.2
  unfold core.Relay.remember
  step as ⟨i, hi⟩
  have hi : i.val = p.val := by scalar_tac
  step as ⟨y, back, hy, hb⟩
  have e : s.peer p.val = toPeer C y := by rw [h.peer hp', hy]; simp only [hi]
  have lv : (s.peer p.val).votes.length = y.votes.val.length := by simp [e, toPeer]
  step as ⟨vs, hvs⟩
  have ev : vs.val.map (toVote C) = (s.peer p.val).votes ++ [toVote C v] := by simp [hvs, e, toPeer]
  have done (u : alloc.vec.Vec core.Vote) (hu : u.val.map (toVote C) = if C.votes < (s.peer p.val).votes.length + 1 then
      ((s.peer p.val).votes ++ [toVote C v]).eraseP (·.pinned ≤ now.nanos) else (s.peer p.val).votes ++ [toVote C v]) :
      Rep LI HI C { r with peers := back { y with votes := u } } (Spec.remember C s now.nanos p.val (toVote C v)) :=
    h.onPeer hp' (y := { y with votes := u }) (by simp [hb, hi]) _ (by rw [← hu, e]; rfl)
  have ll : vs.len.val = (s.peer p.val).votes.length + 1 := by simp [hvs, lv]
  split
  · have c : C.votes < (s.peer p.val).votes.length + 1 := by scalar_tac
    simp only [iter_eq, bind_tc_ok]
    step with position_spec _ _ (fun o : core.Vote => decide ((toVote C o).pinned ≤ now.nanos)) as ⟨o, _, ho⟩
    · intro o _
      simp only [core.Relay.remember.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, le_default,
        bind_tc_ok, key_time]
      rfl
    have f : ((s.peer p.val).votes ++ [toVote C v]).findIdx? (·.pinned ≤ now.nanos) = o.map (·.val) := by
      rw [← ev, List.findIdx?_map, ho, deref_val]; rfl
    rcases o with _ | k
    · exact (spec_ok _).2 (done vs (by rw [if_pos c, List.eraseP_eq_eraseIdx, f, ev]; rfl))
    have hk : k.val < vs.val.length := by simpa [← ev] using idx_lt f
    dsimp only
    step as ⟨_, u, _, hu⟩
    exact done u (by rw [if_pos c, List.eraseP_eq_eraseIdx, f, hu, ← ev, ← List.eraseIdx_map]; rfl)
  · exact (spec_ok _).2 (done vs (by rw [if_neg (by scalar_tac), ev]))

theorem me_eq (p : U32) (me : Option U32) : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32
    (some p) me = ok (decide (me.map (·.val) = some p.val)) := by
  rcases me with _ | q
  · rfl
  · simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, UScalar.eq_equiv, eq_comm]

theorem read_vote_spec [Ext] (w : Within) (h : Rep LI HI C r s) (ok' : Spec.Ok C s) (p : U32)
    (hv : (s.peer p.val).votes.length < 2 ^ 62) (m : Slice U8) (hm : m.val.length < 2 ^ 32) :
    core.Relay.read_vote LI HI r now p m ⦃ x => Rep LI HI C x (Spec.readVote C s now.nanos p.val m.val) ⦄ := by
  have hn := h.fixed.n
  unfold core.Relay.read_vote Spec.readVote
  simp only [bderef, bind_tc_ok, me_eq, bytes.bytes.Bytes.copy_from_slice, lift]
  have hj : (UScalar.cast .Usize p).val = p.val := by scalar_tac
  have hq : (core.convert.num.FromU64U32.from p).val = p.val := by simp
  generalize UScalar.cast .Usize p = j at hj
  generalize core.convert.num.FromU64U32.from p = q at hq
  step with read_subject_spec as ⟨o, ho⟩
  rw [h.fixed.payload, ← ho]
  rcases o with _ | x
  · simpa using h
  have hx : x.len.val ≤ m.val.length := Spec.readSubject_le ho.symm
  simp only [Option.map_some, Option.bind_some, show (toSubject x).len = x.len.val from rfl]
  step with read_varint_spec as ⟨o, ho'⟩
  rw [← ho']
  rcases o with _ | ⟨signer, i⟩
  · simpa using h
  have hi : i.val ≤ m.val.length := (Spec.readVarint_le ho'.symm).2.1
  simp only [Option.map_some, uncurry_apply_pair, show (toSubject x).epoch = x.epoch.val from rfl,
    show (toSubject x).slot = toSlot x.slot from rfl, show (toSubject x).len = x.len.val from rfl, h.fixed.epoch]
  split
  · rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 h
  have c1 : x.epoch.val = r.epoch.val := by scalar_tac
  split
  · rw [if_pos (.inr (.inl (by scalar_tac)))]; exact (spec_ok _).2 h
  have c2 : signer.val = p.val := by scalar_tac
  split
  · rw [if_pos (.inr (.inr (.inl (by scalar_tac))))]; exact (spec_ok _).2 h
  have c3 : p.val < C.n := by scalar_tac
  have hp : p.val < s.peers.length := lt_of_lt_of_le c3 ok'.peers.1
  have hp' : p.val < r.peers.val.length := by simpa [h.peers] using hp
  step as ⟨y, hy⟩
  have e : s.peer p.val = toPeer C y := by rw [h.peer hp', hy]; simp only [hj]
  by_cases c4 : y.blocked = true
  · rw [if_pos c4, if_pos (.inr (.inr (.inr (by rw [e]; exact c4))))]; exact (spec_ok _).2 h
  have c5 : ¬(x.epoch.val ≠ r.epoch.val ∨ signer.val ≠ p.val ∨ C.n ≤ p.val ∨ (s.peer p.val).blocked = true) := by
    rw [e]; simp only [c1, c2, toPeer, c4]; simp; omega
  rw [if_neg c5, if_neg c4, ← h.fixed.me]
  refine spec_bind (Pₘ := fun y : core.Relay L H × wire.Slot => ∃ r1, y = (r1, x.slot) ∧ Rep LI HI C r1
    (if C.me = some p.val then Spec.reach C s now.nanos (toSlot x.slot).view else s)) ?_ ?_
  · by_cases k : C.me = some p.val
    · simp only [k, decide_true, if_true]
      step with reach_spec now h as ⟨r1, h1⟩
      exact h1
    · simpa [k] using h
  rintro _ ⟨r1, rfl, h1⟩
  have k1 : (if C.me = some p.val then Spec.reach C s now.nanos (toSlot x.slot).view else s).peers = s.peers := by
    split
    · exact (reach_same ..).2.2
    · rfl
  generalize (if C.me = some p.val then Spec.reach C s now.nanos (toSlot x.slot).view else s) = s1 at h1 k1 ⊢
  have hp1 : p.val < s1.peers.length := by rwa [k1]
  have hp1' : p.val < r1.peers.val.length := by simpa [h1.peers] using hp1
  rw [uncurry_apply_pair]
  step with holds_spec h1 as ⟨b, hb⟩
  rw [← hb]
  cases b
  swap
  · simpa using h1
  simp only [Bool.false_eq_true, if_false, false_or]
  step as ⟨z, hz⟩
  have e1 : s1.peer p.val = toPeer C z := by rw [h1.peer hp1', hz]; simp only [hj]
  step as ⟨sub, hsub⟩
  step with voted_spec C as ⟨o, ho2⟩
  rw [e1, show m.val.take x.len.val = sub.val by simp [hsub, List.slice], ← ho2]
  rcases o with _ | k
  swap
  · simpa using h1
  simp only [Option.isSome_none, Option.map_none, Bool.false_eq_true, if_false]
  step as ⟨sig, hsig⟩
  step with h1.fixed.serves.part sig (by rw [hsig]; simp; omega) as ⟨o, ho3⟩
  rw [← hsig, ← ho3]
  rcases o with _ | part
  · simpa using h1
  simp only [Option.map_some]
  step as ⟨b3, hb3⟩
  step with w m part as ⟨b4, hb4⟩
  have hr : s1.reached = r1.reached.val := by rw [← h1.state]; rfl
  refine spec_bind (Pₘ := fun y : wire.Slot × Bool => y = (x.slot,
    decide (s1.reached = 0 ∨ Spec.plus s1.reached 1 < (toSlot x.slot).view))) ?_ ?_
  · split
    · rename_i c; simp [hr, c]
    · rename_i c
      have c : ¬r1.reached.val = 0 := by scalar_tac
      simp [hr, c, sat_u64, toSlot]
  rintro _ rfl
  rw [uncurry_apply_pair]
  step as ⟨d, hd⟩
  refine spec_mono (remember_spec now h1 p hp1 (by simpa [Spec.State.peer, k1] using hv) _) fun r2 h2 => ?_
  simpa [toVote, hb3, hb4, hd, hsub, List.slice] using h2

theorem vote_spec [Ext] (w : Within) (h : Rep LI HI C r s) (ok' : Spec.Ok C s) (p : U32)
    (hv : (s.peer p.val).votes.length < 2 ^ 62) (m : Slice U8) (hm : m.val.length < 2 ^ 32) :
    core.Relay.vote LI HI r now p m ⦃ x => Rep LI HI C x (Spec.vote C s now.nanos p.val m.val) ⦄ := by
  have hn := h.fixed.n
  have hj : (UScalar.cast .Usize p).val = p.val := by scalar_tac
  have hv' : ((Spec.heardOf C s now.nanos p.val).peer p.val).votes.length < 2 ^ 62 := by
    unfold Spec.heardOf
    split
    · rw [Spec.peer_changed]; split <;> exact hv
    · exact hv
  unfold core.Relay.vote Spec.vote
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun x => x.1 = r.settings ∧ Rep LI HI C { r with peers := x.2 } (Spec.heardOf C s now.nanos p.val)) ?_ ?_
  · unfold Spec.heardOf
    split
    · rename_i c
      have c : p.val < C.n := by rw [hn, ← hj]; exact c
      have hp : p.val < r.peers.val.length := by have := ok'.peers.1; rw [h.peers] at this; simp at this; omega
      rw [if_pos c]
      step as ⟨d, hd⟩
      step as ⟨y, back, hy, hb⟩
      refine h.onPeer hp (y := { y with heard := d }) (by simp [hb, hj]) _ ?_
      have ht : C.timeout = r.settings.timeout.nanos := congrArg (·.timeout) h.fixed.settings
      simp only [h.peer hp, hy, hj, toPeer, hd, after_eq, ht]
    · rename_i c
      rw [if_neg (by rw [hn, ← hj]; exact c)]
      exact (spec_ok _).2 ⟨rfl, h⟩
  rintro ⟨a, v⟩ ⟨rfl, h1⟩
  exact read_vote_spec now w h1 (ok'.heardOf p.val) p hv' m hm

end Refine.ChainRelay
