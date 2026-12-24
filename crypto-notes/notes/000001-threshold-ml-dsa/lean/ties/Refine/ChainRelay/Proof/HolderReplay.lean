import Refine.ChainRelay.Proof.HolderVote
/-! Rule 10 in the code. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

/-- The relay with vote k of peer i written anew. -/
theorem Rep.onVote (h : Rep LI HI C r s) {i : ℕ} (hi : i < r.peers.val.length) {y : core.PeerState}
    (hy : y = r.peers.val[i]) {k : ℕ} (hk : k < y.votes.val.length) (f : Spec.Vote → Spec.Vote) {v : core.Vote}
    (e : toVote C v = f (toVote C y.votes.val[k])) {u : alloc.vec.Vec core.Vote} (hu : u.val = y.votes.val.set k v)
    {w : alloc.vec.Vec core.PeerState} (hw : w.val = r.peers.val.set i { y with votes := u }) :
    Rep LI HI C { r with peers := w } (s.onPeer i (·.onVote k f)) := by
  refine h.onPeer hi hw _ ?_
  rw [h.peer hi, ← hy]
  simp only [toPeer, Spec.Peer.onVote, hu, map_set (toVote C) _ hk v f e]
theorem Rep.withReplay (h : Rep LI HI C r s) (t : Option core.time.Duration) (c : core.Counts) :
    Rep LI HI C { r with replay := t, counts := c } { s with replay := t.map (·.nanos), counts := toCounts c } :=
  ⟨h.fixed, by rw [← h.state]; rfl⟩

theorem sub_one (x : U64) : (core.num.U64.saturating_sub x 1#u64).val = x.val - 1 := by
  have : max 0 (x.val - 1) < 2 ^ UScalarTy.U64.numBits := lt_of_le_of_lt (by omega) x.hBounds
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt this).trans (Nat.zero_max _)

theorem unplayed_spec (h : Rep LI HI C r s) (p : U32) (m : Slice U8) :
    core.Relay.unplayed LI HI r now p m ⦃ x => Rep LI HI C x (Spec.unplayed s now.nanos p.val m.val) ⦄ := by
  unfold core.Relay.unplayed Spec.unplayed
  step as ⟨i, hi⟩
  have hi : i.val = p.val := by scalar_tac
  split
  swap
  · have : s.peer p.val = {} := by
      have : s.peers.length ≤ p.val := by rw [h.peers, List.length_map]; scalar_tac
      simp [Spec.State.peer, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
    simpa [this] using h
  have hp : p.val < r.peers.val.length := by scalar_tac
  step as ⟨y, hy⟩
  have e : s.peer p.val = toPeer C y := by rw [h.peer hp, hy]; simp only [hi]
  simp only [iter_eq, bind_tc_ok, lift]
  step with position_spec _ _ (fun o : core.Vote => decide ((toVote C o).message = m.val)) as ⟨o, _, ho⟩
  · intro o _
    simp only [core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut, beq_eq, bind_tc_ok]
    rfl
  have f : (s.peer p.val).votes.findIdx? (·.message = m.val) = o.map (·.val) := by
    rw [e, ho, deref_val]; exact List.findIdx?_map
  rw [f]
  rcases o with _ | k
  · exact (spec_ok _).2 h
  have hk : k.val < y.votes.val.length := by simpa [e, toPeer] using idx_lt f
  simp only [Option.map_some]
  step as ⟨y', back, hy', hb⟩
  rw [← hy] at hy'; subst hy'
  step as ⟨v, back1, hv, hb1⟩
  have on := h.onVote hp (y := y') (by rw [hy]; simp only [hi]) hk (fun v => { v with early := true })
    (v := { v with early := true }) (by rw [hv]; rfl) (u := back1 { v with early := true }) (by simp [hb1])
    (w := back { y' with votes := back1 { v with early := true } }) (by simp [hb, hi])
  have hc : { s.counts with replayed := s.counts.replayed - 1 } =
      toCounts { r.counts with replayed := core.num.U64.saturating_sub r.counts.replayed 1#u64 } := by
    rw [← h.state]; simp only [toState, toCounts, sub_one]
  have hr : s.replay = r.replay.map (·.nanos) := by rw [← h.state]; rfl
  rw [hc, hr]
  rcases e' : r.replay with _ | t
  · simp only [Option.isNone_none, if_true]
    step as ⟨d, hd⟩
    step as ⟨d', hd'⟩
    rw [Option.map_none, Option.getD_none, ← hd, ← after_eq, ← hd']
    exact on.withReplay (some d') _
  · simp only [Option.isNone_some, Bool.false_eq_true, if_false, spec_ok]
    exact on.withReplay (some t) _

/-- A vote that is owed is early no longer. -/
def played (s : Spec.State) (v : Spec.Vote) : Spec.Vote := if Spec.owes s v then { v with early := false } else v
/-- The replays of peer i among these votes. -/
def replays (s : Spec.State) (i : ℕ) (l : List Spec.Vote) : List Spec.Action :=
  (l.filter (Spec.owes s)).map fun v => .replay i v.message
theorem replays_le (s : Spec.State) (i : ℕ) (l : List Spec.Vote) : (replays s i l).length ≤ l.length := by
  simpa [replays] using List.length_filter_le _ l
theorem plus_plus (a b c : ℕ) : Spec.plus (Spec.plus a b) c = Spec.plus a (b + c) := by unfold Spec.plus; omega
theorem plus_zero (x : U64) : Spec.plus x.val 0 = x.val := by
  have : x.val < 2 ^ 64 := x.hBounds
  rw [Spec.plus, top_eq]; omega

theorem replay_of_spec (h : Rep LI HI C r s) (i : Usize) (hi : i.val < s.peers.length) (hn : s.peers.length ≤ 2 ^ 32)
    (ha : s.actions.length + (s.peer i.val).votes.length < 2 ^ 63) : core.Relay.replay_of LI HI r i ⦃ x => Rep LI HI C x
      { s.onPeer i.val fun y => { y with votes := y.votes.map (played s) } with
        actions := s.actions ++ replays s i.val (s.peer i.val).votes
        counts := { s.counts with replayed := Spec.plus s.counts.replayed (replays s i.val (s.peer i.val).votes).length } } ⦄ := by
  have := usize_max h.fixed.words
  have hi' : i.val < r.peers.val.length := by simpa [h.peers] using hi
  have ho : s.owed = r.owed.val ∧ s.reached = r.reached.val := by rw [← h.state]; exact ⟨rfl, rfl⟩
  have hc : s.counts = toCounts r.counts := by rw [← h.state]; rfl
  unfold core.Relay.replay_of core.Relay.replay_of_loop
  step as ⟨y, hy⟩
  have e : s.peer i.val = toPeer C y := by rw [h.peer hi', hy]
  have ev : (s.peer i.val).votes = y.votes.val.map (toVote C) := by rw [e]; rfl
  have lv : (s.peer i.val).votes.length = y.votes.val.length := by simp [ev]
  refine spec_bind (index_loop _
    (fun k (x : alloc.vec.Vec core.PeerState × alloc.vec.Vec core.Action × core.Counts) =>
      (∃ u : alloc.vec.Vec core.Vote, x.1.val = r.peers.val.set i.val { y with votes := u } ∧
        u.val.map (toVote C) = Upto (played s) (s.peer i.val).votes k) ∧
      x.2.1.val.map toAction = s.actions ++ replays s i.val ((s.peer i.val).votes.take k) ∧
      toCounts x.2.2 = { s.counts with
        replayed := Spec.plus s.counts.replayed (replays s i.val ((s.peer i.val).votes.take k)).length })
    (fun x => (∃ u : alloc.vec.Vec core.Vote, x.1.val = r.peers.val.set i.val { y with votes := u } ∧
        u.val.map (toVote C) = (s.peer i.val).votes.map (played s)) ∧
      x.2.1.val.map toAction = s.actions ++ replays s i.val (s.peer i.val).votes ∧
      toCounts x.2.2 = { s.counts with
        replayed := Spec.plus s.counts.replayed (replays s i.val (s.peer i.val).votes).length })
    _ _ _ (by simp) ⟨⟨y.votes, by show _ = r.peers.val.set i.val y; simp [hy], by simp [Upto, ev]⟩, by simp [replays, h.actions],
      by simp [replays, hc, toCounts, plus_zero]⟩ ?_ ?_) ?_
  · rintro k it it' ⟨ps, acts, c⟩ hk en ⟨⟨u, h1, h2⟩, h3, h4⟩
    dsimp only at h1 h3 h4
    have lu : u.val.length = y.votes.val.length := by simpa [upto_length, lv] using congrArg List.length h2
    have hk' : k.val < u.val.length := by simpa [lu] using hk
    obtain ⟨hl, here, next⟩ := upto_step _ _ h2 hk'
    have lp : i.val < ps.val.length := by simpa [h1] using hi'
    have at' : ps.val[i.val] = { y with votes := u } := by simp [h1]
    have tk := List.take_succ_eq_append_getElem hl
    have la : acts.val.length ≤ s.actions.length + k.val := by
      have := congrArg List.length h3
      have := replays_le s i.val ((s.peer i.val).votes.take k.val)
      simp only [List.length_map, List.length_append, List.length_take] at *
      omega
    simp only [core.Relay.replay_of_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, bclone]
    step as ⟨z, hz⟩
    rw [at'] at hz; subst hz
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    rw [at'] at hz; subst hz
    step as ⟨v', hv'⟩
    rw [← hv] at hv'; subst hv'
    have ow : Spec.owes s (toVote C v') = decide (v'.early ∧ r.owed.val ≤ v'.slot.view.val ∧
        v'.slot.view.val ≤ (core.num.U64.saturating_add r.reached 1#u64).val) := by
      simp only [Spec.owes, ho, sat_u64]; rfl
    have skip (no : Spec.owes s (toVote C v') = false) : (∃ u : alloc.vec.Vec core.Vote,
        ps.val = r.peers.val.set i.val { y with votes := u } ∧
        u.val.map (toVote C) = Upto (played s) (s.peer i.val).votes (k.val + 1)) ∧
        acts.val.map toAction = s.actions ++ replays s i.val ((s.peer i.val).votes.take (k.val + 1)) ∧
        toCounts c = { s.counts with
          replayed := Spec.plus s.counts.replayed (replays s i.val ((s.peer i.val).votes.take (k.val + 1))).length } := by
      have same : replays s i.val ((s.peer i.val).votes.take (k.val + 1)) =
          replays s i.val ((s.peer i.val).votes.take k.val) := by
        rw [tk, ← here, ← hv]; simp [replays, List.filter_append, no]
      rw [same]
      refine ⟨⟨u, h1, ?_⟩, h3, h4⟩
      rw [← next v' (by rw [← hv, played, no]; rfl), hv]; simp
    split
    swap
    · rename_i c1; exact (spec_ok _).2 ⟨_, rfl, skip (by rw [ow]; simp [c1])⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip (by rw [ow]; simp; scalar_tac)⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip (by rw [ow]; simp; scalar_tac)⟩
    have yes : Spec.owes s (toVote C v') = true := by rw [ow]; simp; scalar_tac
    step as ⟨z, back, hz, hb⟩
    rw [at'] at hz; subst hz
    step as ⟨w, back1, hw, hb1⟩
    rw [← hv] at hw; subst hw
    step as ⟨n, hn'⟩
    subst hb hb1
    step as ⟨z, hz⟩
    have hz' : z.votes = u.set k { w with early := false } := by rw [hz]; simp
    have : k.val < z.votes.val.length := by rw [hz']; simpa using hk'
    step as ⟨w', hw'⟩
    have hm : w'.message = w.message := by rw [hw']; simp [hz']
    step as ⟨acts', ha'⟩
    have more : replays s i.val ((s.peer i.val).votes.take (k.val + 1)) =
        replays s i.val ((s.peer i.val).votes.take k.val) ++ [.replay i.val w.message.val] := by
      rw [tk, ← here, ← hv]; simp only [replays, List.filter_append, List.filter_cons, yes]; simp [toVote]
    have cast : (UScalar.cast .U32 i).val = i.val := by scalar_tac
    refine ⟨_, rfl, ⟨u.set k { w with early := false }, by simp [h1], ?_⟩, ?_, ?_⟩
    · simpa using next { w with early := false } (by rw [← hv, played, yes]; rfl)
    · simp [ha', h3, more, toAction, cast, hm]
    · have := congrArg (·.replayed) h4
      simp only [toCounts] at this h4 ⊢
      rw [hn', this, plus_plus, more, List.length_append]
      simp only [Spec.Counts.mk.injEq] at h4 ⊢
      simp [h4]
  · rintro it it' ⟨ps, acts, c⟩ en hI
    simp only [core.Relay.replay_of_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [show y.votes.len.val = (s.peer i.val).votes.length by simp [lv], upto_all, List.take_length] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rintro ⟨ps, acts, c⟩ ⟨⟨u, h1, h2⟩, h3, h4⟩
  have on := h.onPeer hi' h1 (fun y => { y with votes := y.votes.map (played s) }) (by rw [← h2, e]; rfl)
  refine (spec_ok _).2 ⟨h.fixed, ?_⟩
  rw [← on.state, ← h3, ← h4]; rfl

/-- The replays of the first k peers. -/
def replaysUpto (s : Spec.State) (k : ℕ) : List Spec.Action :=
  (s.peers.zipIdx.take k).flatMap fun (p, i) => if p.blocked then [] else replays s i p.votes
theorem replaysUpto_succ {k : ℕ} (hk : k < s.peers.length) : replaysUpto s (k + 1) =
    replaysUpto s k ++ if s.peers[k].blocked then [] else replays s k s.peers[k].votes := by
  rw [replaysUpto, List.take_succ_eq_append_getElem (by simpa using hk)]
  simp [replaysUpto]
theorem replaysUpto_le : ∀ k ≤ s.peers.length, (replaysUpto s k).length ≤ ((s.peers.take k).map (·.votes.length)).sum
  | 0, _ => by simp [replaysUpto]
  | k + 1, hk => by
    have := replaysUpto_le k (by omega)
    have := replays_le s k s.peers[k].votes
    rw [replaysUpto_succ hk, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, List.length_append]
    split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil] <;> omega
theorem sum_take_le (l : List Spec.Peer) (k : ℕ) :
    ((l.take k).map (·.votes.length)).sum ≤ (l.map (·.votes.length)).sum := by
  conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.sum_append]
  omega

theorem replay_spec (h : Rep LI HI C r s) (ok' : Spec.Ok C s)
    (ha : s.actions.length + (s.peers.map (·.votes.length)).sum < 2 ^ 63) :
    core.Relay.impl.replay LI HI r ⦃ x => Rep LI HI C x (Spec.replay s) ⦄ := by
  let G : Spec.Peer → Spec.Peer := fun p => if p.blocked then p else { p with votes := p.votes.map (played s) }
  have lp : s.peers.length = r.peers.val.length := by simp [h.peers]
  have hc : s.counts = toCounts r.counts := by rw [← h.state]; rfl
  unfold core.Relay.impl.replay core.Relay.impl.replay_loop
  refine index_loop _ (fun k (x : core.Relay L H) => Rep LI HI C x { s with
    replay := none, peers := Upto G s.peers k, actions := s.actions ++ replaysUpto s k
    counts := { s.counts with replayed := Spec.plus s.counts.replayed (replaysUpto s k).length } }) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨h.fixed, ?_⟩
    simp only [show (0#usize).val = 0 from rfl, Upto, replaysUpto, List.take_zero, List.map_nil, List.nil_append,
      List.drop_zero, List.flatMap_nil, List.append_nil, List.length_nil, hc, toCounts, plus_zero]
    rw [← h.state]; rfl
  · intro i it it' x hi e hx
    have hi : i.val < s.peers.length := by simpa [lp] using hi
    have lx : i.val < x.peers.val.length := by
      have := congrArg List.length hx.peers
      simp only [upto_length, List.length_map] at this; omega
    have here : toPeer C x.peers.val[i.val] = s.peers[i.val] := (upto_step _ _ hx.peers.symm lx).2.1
    simp only [core.Relay.impl.replay_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    rw [← hy] at here
    have hb : y.blocked = s.peers[i.val].blocked := by rw [← here]; rfl
    split
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have : Upto G s.peers (i.val + 1) = Upto G s.peers i.val := by
        rw [upto_succ _ _ hi, show G s.peers[i.val] = s.peers[i.val] by simp [G, ← hb, c]]
        obtain ⟨hl, e'⟩ := List.getElem?_eq_some_iff.1 (upto_get G _ hi)
        rw [← e', List.set_getElem_self]
      rw [this, replaysUpto_succ hi, if_pos (hb ▸ c), List.append_nil]
      exact hx
    rename_i c
    have pe := (hx.peer lx).trans (hy ▸ here)
    have b1 := replaysUpto_le (s := s) i.val hi.le
    have b2 := sum_take_le s.peers (i.val + 1)
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append] at b2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b2
    step with replay_of_spec hx i (by simpa [upto_length] using hi) (by simpa [upto_length] using ok'.peers.2)
      (by rw [pe]; simp only [List.length_append]; omega) as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_⟩
    rw [pe] at hx'
    have : Upto G s.peers (i.val + 1) =
        (Upto G s.peers i.val).modify i.val fun y => { y with votes := y.votes.map (played s) } := by
      rw [upto_succ _ _ hi, List.modify_eq_set_getElem?, upto_get _ _ hi]
      simp [G, ← hb, c]
    rw [this, replaysUpto_succ hi, if_neg (hb ▸ c), List.length_append, ← plus_plus, ← List.append_assoc]
    exact hx'
  · intro it it' x e hx
    simp only [core.Relay.impl.replay_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show r.peers.len.val = s.peers.length by simp [lp], upto_all, replaysUpto,
      List.take_of_length_le (by simp)] at hx
    exact hx

end Refine.ChainRelay
