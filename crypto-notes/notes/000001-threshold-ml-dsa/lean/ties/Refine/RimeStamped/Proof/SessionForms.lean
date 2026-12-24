import Refine.RimeStamped.Proof.SessionBase
/-! # States of another key, and the calls of other forms, are refused -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess
variable (h : Ready O x g a)
include h
/-- After the test of the handle, the test of the owner refuses. -/
theorem not_owned {α : Type} {o : session.Owner} (f : ¬ Owns g a o) (c : Prop) [Decidable c] (k : Result (Res α)) :
    (if c then ok (.Err .Refused) else session.Signer.owns x o >>= fun b => if b then k else ok (.Err .Refused) : Result (Res α)) ⦃ Stops ⦄ :=
  spec_ite (fun _ => refused') fun _ => spec_bind (owns_spec h _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
theorem open_offer_spec (fresh) : rime.open.Signer.open_offer x fresh ⦃ r => r = .Err .Refused ⦄ := by
  unfold rime.open.Signer.open_offer
  simp [h.keyed.row.form, form_differs (f := .Stamped) (y := .Open) nofun]
theorem open_commit_spec (o b fresh) : rime.open.Signer.open_commit x o b fresh ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.n
  unfold rime.open.Signer.open_commit
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨_, rfl, h2⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (quorum_spec _ _ _ _ (by omega)) fun _ _ => spec_ite (fun _ => ?_) fun _ => malformed)
  simp only [array_ne, bind_tc_ok]
  refine spec_ite (fun _ => refused') fun _ => spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => ?_) fun _ => refused'
  exact spec_bind (open_offer_spec h fresh) fun r e => stops_on (.inr ⟨_, e, rfl⟩) _ residual
theorem ask_plain_spec (c b) : once.Signer.ask_plain x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold once.Signer.ask_plain
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_at h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (take_at h2 _) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (byte_at h3) ?_)
  rintro ⟨_, r4⟩ (⟨_, rfl, h4⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (take_at h4 _) ?_)
  rintro ⟨_, r5⟩ (⟨_, rfl, h5, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (rest_at h5) ?_)
  rintro ⟨_, r6⟩ ⟨_, rfl, -⟩
  refine try_ok _ _ (spec_bind (place_small _ _) fun p hp => ?_)
  step as ⟨k, hk⟩
  simp only [array_ne, bind_tc_ok, h.keyed.row.form, form_differs (f := .Stamped) (y := .Plain) nofun, if_true]
  exact spec_ite (fun _ => refused') fun _ => spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => refused') fun _ => refused'
theorem ask_foreign (c : once.Bound) (f : ¬ Owns g a c.x.owner) (b) : once.Signer.ask x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold once.Signer.ask
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (byte_at h3) ?_)
  rintro ⟨_, r4⟩ (⟨_, rfl, h4⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (take_at h4 _) ?_)
  rintro ⟨_, r5⟩ (⟨_, rfl, h5, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (rest_at h5) ?_)
  rintro ⟨_, r6⟩ ⟨_, rfl, -⟩
  refine try_ok _ _ (spec_bind (show content.CONTEXT ⦃ _ => True ⦄ by unfold content.CONTEXT content.STAMP; step*) fun _ _ =>
    spec_ite (fun _ => malformed) fun _ => ?_)
  simp only [array_ne, bind_tc_ok]
  exact not_owned h f _ _
theorem sign_once_foreign (q : once.Asked) (k) (f : ¬ (dig k = g.gid ∧ Owns g a q.b.x.owner)) (s c m) :
    once.Signer.sign_once x q k s c m ⦃ r => Refuses r .refused ⦄ := by
  unfold once.Signer.sign_once
  exact spec_bind (serves_key h k _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem read_open_spec (c : rime.open.OpenCommitted) (f : ¬ Owns g a c.owner) (b) : rime.open.Signer.read_open_reveal x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := h.keyed.row.attempts; have := big
  unfold rime.open.Signer.read_open_reveal
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r1'⟩ (⟨_, rfl, h1'⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (take_at h1' _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (part_len_at h.keyed.row) fun n hn => ?_)
  step as ⟨j, hj⟩
  refine spec_bind (take_at h2 _) ?_
  rintro ⟨_, r3⟩ (⟨_, rfl, h3, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (byte_at h3) ?_)
  rintro ⟨_, r4⟩ (⟨_, rfl, h4⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [core.convert.IntoFrom.into, lift, bind_tc_ok]
  refine spec_bind (take_at h4 _) ?_
  rintro ⟨_, r5⟩ (⟨_, rfl, h5, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (rest_at h5) ?_)
  rintro ⟨_, r6⟩ ⟨_, rfl, -⟩
  refine try_ok _ _ (spec_bind (place_small _ _) fun p hp => ?_)
  step as ⟨k, hk⟩
  simp only [array_ne, bind_tc_ok]
  exact not_owned h f _ _
theorem read_open_pair_spec (c : rime.open.OpenCommitted) (f : ¬ Owns g a c.owner) (b) : rime.open.Signer.read_open_pair x c b ⦃ Stops ⦄ := by
  have := big
  unfold rime.open.Signer.read_open_pair params.SIGNATURE
  step as ⟨i, hi⟩
  refine spec_ite (fun _ => malformed) fun c1 => spec_ite (fun _ => malformed) fun _ => ?_
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨s, hs⟩
  exact spec_bind (read_open_spec h c f s) fun r e => stops_on e _ residual
theorem open_reveal_spec (q : rime.open.OpenRequest) (k) (f : ¬ (dig k = g.gid ∧ Owns g a q.c.owner)) (s c m) :
    rime.open.Signer.open_reveal x q k s c m ⦃ Stops ⦄ := by
  unfold rime.open.Signer.open_reveal
  exact spec_bind (serves_key h k _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
theorem open_both_spec (q : rime.open.OpenRequest) (k) (f : ¬ (dig k = g.gid ∧ Owns g a q.c.owner)) (s c m b) :
    rime.open.Signer.open_reveal_and_sign x q k s c m b ⦃ Stops ⦄ := by
  have := big
  unfold rime.open.Signer.open_reveal_and_sign params.SIGNATURE
  step as ⟨i, hi⟩
  exact spec_ite (fun _ => malformed) fun _ => spec_bind (open_reveal_spec h q k f s c m) fun r e => stops_on e _ residual
theorem open_sign_spec (c : rime.open.OpenRevealed) (f : ¬ Owns g a c.c.owner) (b) : rime.open.Signer.open_sign x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold rime.open.Signer.open_sign params.SIGNATURE
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (wiped_spec _ _) fun _ _ => ?_)
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  refine spec_bind (take_at h2 _) ?_
  rintro ⟨_, r3⟩ (⟨_, rfl, h3, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [array_ne, bind_tc_ok]
  exact not_owned h f _ _
theorem parcel_spec (gid j ek) : repair.Signer.repair_parcel x gid j ek ⦃ r => Refuses r .refused ⦄ := by
  have e : repair.repairable x.g j = ok (.Err .Refused) := by unfold repair.repairable params.Suite.seeded; rw [h.keyed.row.suite]; simp
  unfold repair.Signer.repair_parcel
  simp only [e, bind_tc_ok]
  exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
theorem early_foreign (q : session.Pending) (k) (f : ¬ (dig k = g.gid ∧ Owns g a q.c.owner)) (s c m b) :
    pair.Signer.reveal_early x q k s c m b ⦃ Stops ⦄ := by
  unfold pair.Signer.reveal_early session.Pending.impl.signers
  rw [h.keyed.row.bound]
  refine spec_bind value_len_spec fun _ _ => spec_ite (fun _ => malformed) fun _ => ?_
  simp only [bind_tc_ok]
  refine spec_bind (place_spec _ _) fun _ _ => spec_bind (?_ : session.Signer.reveal x q k s c m ⦃ Stops ⦄) fun r e => stops_on e _ residual
  unfold session.Signer.reveal
  exact spec_bind (serves_key h k _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
theorem commit_foreign (o : session.Offer) (f : ¬ Owns g a o.owner) (b fresh) : once.Signer.commit_once x o b fresh ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.n
  unfold once.Signer.commit_once
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (array_at h1 _) ?_)
  rintro ⟨_, r2⟩ (⟨_, rfl, h2⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (word_at h2) ?_)
  rintro ⟨_, r3⟩ (⟨_, rfl, h3⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (quorum_spec _ _ _ _ (by omega)) fun _ _ => spec_ite (fun _ => ?_) fun _ => malformed)
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun _ _ => spec_ite (fun _ => ?_) fun _ => refused'
  exact spec_bind (owns_spec h _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
theorem bind_foreign (c : once.Drawn) (f : ¬ Owns g a c.x.owner) (b) : once.Signer.bind x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold once.Signer.bind
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_at h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (done_at h2) ?_)
  rintro _ (⟨rfl, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (place_small _ _) fun p hp => ?_)
  step as ⟨k, hk⟩
  simp only [array_ne, bind_tc_ok]
  exact not_owned h f _ _
theorem listed_any (q : session.CommitRequest) (hq : q.bound = true → q.handles.val.length = 64 * ρ.t) :
    session.Signer.listed x q ⦃ _ => True ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  unfold session.Signer.listed
  split_ifs with c
  swap; · simp
  step as ⟨i, hi⟩
  have := ones_le q.s.val (x.share.i.val - 1)
  have hp := h.party; have := a.i.isLt
  step as ⟨p, hp'⟩
  · unfold IsParty at hp; scalar_tac
  refine spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun b hb => ?_
  split_ifs with d
  swap; · simp
  obtain ⟨S, s1, s2, s3⟩ := hb.1 d
  have := rank_lt s3
  rw [s1, hp, Nat.add_sub_cancel, ones_rank] at hi
  have := hq c; have := h.keyed.row.t
  step*
theorem other_commit (o b fresh) : session.Signer.commit x o b fresh ⦃ Stops ⦄ := by
  unfold session.Signer.commit
  refine spec_bind (read_commit_spec _ b) fun r hr => ?_
  rw [h.keyed.row.t] at hr
  have no (q : session.CommitRequest) (hq : q.bound = true → q.handles.val.length = 64 * ρ.t) : session.Signer.fits x o q ⦃ r => r = false ⦄ := by
    unfold session.Signer.fits session.Signer.takes
    simp only [h.keyed.row.form, h.keyed.row.shaped, form_is, lift, bind_tc_ok, LawfulMonad.bind_assoc]
    exact spec_bind (same_spec _ _) fun _ _ => spec_bind (owns_spec h _) fun _ _ => spec_bind (listed_any h q hq) fun _ _ => by simp
  obtain ⟨q, rfl, q1, -, e⟩ | ⟨q, rfl, -, q2, e⟩ | ⟨rfl, n1, n2⟩ := hr
  · exact try_ok _ _ (spec_bind (no q (by simp [q1])) fun _ u => by rw [if_neg (by simp [u])]; exact refused')
  · exact try_ok _ _ (spec_bind (no q fun _ => q2) fun _ u => by rw [if_neg (by simp [u])]; exact refused')
  · exact halts _ residual
theorem other_read (c : session.Committed) (hc : ¬ Owns g a c.owner) (b) : session.Signer.read_reveal x c b ⦃ Stops ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have ht := h.keyed.row.t; have hK := h.keyed.row.attempts; have := h.keyed.row.n
  have rd : session.read_pending x.g.row c b ⦃ r => (∃ hd q, r = .Ok (hd, q) ∧ q.c = c) ∨ r = .Err .Malformed ⦄ := by
    unfold session.read_pending
    refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
    rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩); swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
    refine try_ok _ _ (spec_bind (word_at h1) ?_)
    rintro ⟨_, r2⟩ (⟨s, rfl, h2⟩ | ⟨rfl, c⟩); swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
    refine try_ok _ _ ?_
    simp only [lift, bind_tc_ok]
    step as ⟨n, hn⟩
    refine spec_bind (take_at h2 n) ?_
    rintro ⟨_, r3⟩ (⟨cms, rfl, h3, l3⟩ | ⟨rfl, c⟩); swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
    refine try_ok _ _ (spec_bind (part_len_at h.keyed.row) fun p hp => ?_)
    refine spec_bind (Usize.mul_spec (show p.val * x.g.row.attempts.val ≤ Usize.max by rw [hp, hK]; omega)) fun m hm => ?_
    refine spec_bind (take_at h3 m) ?_
    rintro ⟨_, r4⟩ (⟨sum, rfl, h4, l4⟩ | ⟨rfl, c⟩); swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
    refine try_ok _ _ (spec_bind (byte_at h4) ?_)
    rintro ⟨_, r5⟩ (⟨len, rfl, h5⟩ | ⟨rfl, c⟩); swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
    refine try_ok _ _ (spec_bind (take_at h5 _) ?_)
    rintro ⟨_, r6⟩ (⟨ctx, rfl, h6, l6⟩ | ⟨rfl, c⟩); swap; · exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 (.inr rfl))
    refine try_ok _ _ (spec_bind (rest_at h6) ?_)
    rintro ⟨_, r7⟩ ⟨msg, rfl, -⟩
    exact try_ok _ _ ((spec_ok _).2 (.inl ⟨_, _, rfl, rfl⟩))
  unfold session.Signer.read_reveal
  refine spec_bind rd ?_
  rintro _ (⟨hd, q, rfl, rfl⟩ | rfl); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (quorum_spec _ _ _ _ (by omega)) fun _ u => spec_ite (fun d => ?_) fun d => malformed)
  refine spec_bind (Pₘ := fun r => r = false) ?_ fun _ e => by rw [if_neg (by simp [e])]; exact refused'
  unfold session.Signer.names
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun _ _ => spec_bind (owns_spec h _) fun o ho => ?_
  obtain rfl : o = false := by by_contra z; exact hc (ho.1 (by simpa using z))
  step*
theorem other_pair (c b) : pair.Signer.read_pair x c b ⦃ Stops ⦄ := by
  unfold pair.Signer.read_pair pair.serves
  rw [h.keyed.row.bound]
  refine spec_bind value_len_spec fun _ _ => ?_
  simp only [h.keyed.row.form, form_is, lift, bind_tc_ok]
  rw [if_pos (by simp)]; exact malformed
theorem other_reveal (q : session.Pending) (k) (f : ¬ (dig k = g.gid ∧ Owns g a q.c.owner)) (s c m) :
    session.Signer.reveal x q k s c m ⦃ Stops ⦄ := by
  unfold session.Signer.reveal
  exact spec_bind (serves_key h k _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
theorem other_respond (c : session.Flagged) (f : ¬ Owns g a c.owner) (b) : session.Signer.respond_to x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem
  unfold session.Signer.respond_to
  refine spec_bind (respond_read _ h.keyed.row.attempts (by omega) b) ?_
  rintro _ (⟨hd, w, want, rfl, hw, e⟩ | ⟨rfl, no⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (ones_count _ (by rw [deref_val]; exact hw) (by omega)) fun n _ => ?_)
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun u _ => spec_bind (owns_spec h _) fun o ho => spec_ite (fun d => ?_) fun _ => refused'
  simp only [Bool.and_eq_true] at d
  exact absurd (ho.1 d.1.2) f
theorem other_signs (c b) : session.Signer.sign x c b ⦃ Stops ⦄ ∧ session.Signer.flag x c b ⦃ Stops ⦄ ∧
    wanted.Signer.sign_wanted x c b ⦃ Stops ⦄ := by
  unfold session.Signer.sign session.Signer.flag wanted.Signer.sign_wanted
  simp only [h.keyed.row.form, h.keyed.row.shaped, h.keyed.row.wanted, form_differs (f := .Stamped) (y := .Masked) nofun,
    form_differs (f := .Stamped) (y := .Flags) nofun, bind_tc_ok]
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos (by simp)]; exact refused'
  · rw [if_pos (by simp)]; exact refused'
  · step as ⟨_, _⟩
    rw [if_pos (by simp)]; exact refused'
end Sess
end Rime.Mldsa87.StampedTie
