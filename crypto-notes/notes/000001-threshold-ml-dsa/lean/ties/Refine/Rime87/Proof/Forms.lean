import Refine.Rime87.Proof.SessionPair
/-! # The calls of other forms refuse on a key of the mode -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Sess
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

section
omit X
variable {α β : Type}
theorem malformed : (ok (.Err .Malformed) : Result (Res α)) ⦃ Stops ⦄ := (spec_ok _).2 (.inl ⟨_, rfl, rfl⟩)
theorem refused' : (ok (.Err .Refused) : Result (Res α)) ⦃ Stops ⦄ := (spec_ok _).2 (.inr ⟨_, rfl, rfl⟩)
/-- The question mark on a result that stops. -/
theorem stops_on {r : Res β} (h : Stops r) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α))
    (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) : (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ Stops ⦄ := by
  obtain ⟨e, rfl, h⟩ | ⟨e, rfl, h⟩ := h <;> refine try_err _ _ ?_ <;> rw [hf]
  exacts [(spec_ok _).2 (.inl ⟨_, rfl, h⟩), (spec_ok _).2 (.inr ⟨_, rfl, h⟩)]
theorem halts (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) β → Result (Res α))
    (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) : (core.result.Result.Insts.CoreOpsTry.branch (.Err .Malformed) >>= f) ⦃ Stops ⦄ :=
  stops_on (.inl ⟨_, rfl, rfl⟩) f hf
theorem form_ne (y : params.Form) (h : ¬ formName = y) :
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm formName y = ok true :=
  ne_of_eq (c := false) _ ((form_eq _ _).trans (congrArg ok (decide_eq_false h)))
theorem place_small (s i : U16) : sets.place s i ⦃ r => r.val < 2 ^ 16 ⦄ :=
  spec_mono (place_spec s i) fun r h => by have := ones_le s.val (i.val - 1); scalar_tac
theorem total_len_spec {row : params.Row} (hr : IsRow row ρ) : content.total_len row ⦃ r => r.val < 2 ^ 20 ⦄ := by
  have := sizes ρ hr.mem; have := hr.level.k; have := hr.attempts; have := big
  have e : row.bases.len.val = 0 := by simp [hr.bases]
  unfold content.total_len content.highs_len
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨f, hf⟩
  simp only [*] at *; omega
end
variable (h : Ready O x g a)
include h
/-- After the test of the handle, the test of the owner refuses. -/
theorem not_owned {α : Type} {o : session.Owner} (f : ¬ Owns g a o) (c : Prop) [Decidable c] (k : Result (Res α)) :
    (if c then ok (.Err .Refused) else session.Signer.owns x o >>= fun b => if b then k else ok (.Err .Refused) : Result (Res α)) ⦃ Stops ⦄ :=
  spec_ite (fun _ => refused') fun _ => spec_bind (owns_spec h _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
theorem open_offer_spec (fresh) : rime.open.Signer.open_offer x fresh ⦃ r => r = .Err .Refused ⦄ := by
  unfold rime.open.Signer.open_offer
  simp [form_at h.keyed.row, form_ne .Open]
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
theorem commit_once_spec (o b fresh) : once.Signer.commit_once x o b fresh ⦃ Stops ⦄ := by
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
  refine spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => ?_) fun _ => refused'
  step as ⟨e, he⟩
  rw [if_pos (by simpa [h.keyed.row.bases] using he)]
  exact refused'
theorem bind_spec (c b) : once.Signer.bind x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold once.Signer.bind
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_len_spec h.keyed.row) fun n hn => ?_
  step as ⟨j, hj⟩
  refine spec_bind (take_at h1 _) ?_
  rintro ⟨_, r2⟩ (⟨_, rfl, h2, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (done_at h2) ?_)
  rintro _ (⟨rfl, -⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ (spec_bind (place_small _ _) fun p hp => ?_)
  step as ⟨k, hk⟩
  simp only [array_ne, bind_tc_ok, form_at h.keyed.row, form_ne .Stamped formName_stamped.1, if_true]
  exact spec_ite (fun _ => refused') fun _ => spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => refused') fun _ => refused'
theorem ask_plain_spec (c b) : once.Signer.ask_plain x c b ⦃ Stops ⦄ := by
  have := sizes ρ h.keyed.row.mem; have := h.keyed.row.t; have := big
  unfold once.Signer.ask_plain
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨_, rfl, h1⟩ | ⟨rfl, -⟩); swap; · exact halts _ residual
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (total_len_spec h.keyed.row) fun n hn => ?_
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
  simp only [array_ne, bind_tc_ok, form_at h.keyed.row, form_ne .Plain formName_plain.1, if_true]
  exact spec_ite (fun _ => refused') fun _ => spec_bind (owns_spec h _) fun _ _ => spec_ite (fun _ => refused') fun _ => refused'
theorem ask_spec (c : once.Bound) (f : ¬ Owns g a c.x.owner) (b) : once.Signer.ask x c b ⦃ Stops ⦄ := by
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
theorem sign_once_spec (q : once.Asked) (k) (f : ¬ (dig k = g.gid ∧ Owns g a q.b.x.owner)) (s c m) :
    once.Signer.sign_once x q k s c m ⦃ Stops ⦄ := by
  unfold once.Signer.sign_once
  exact spec_bind (serves_key h k _) fun _ ho => spec_ite (fun d => absurd (ho.1 d) f) fun _ => refused'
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
omit h X in
theorem repairable_spec {y : group.Group} (hr : IsRow y.row ρ) (j : U16) : repair.repairable y j = ok (.Err .Refused) := by
  unfold repair.repairable params.Suite.seeded; rw [hr.suite, suiteName]; split_ifs <;> simp
theorem parcel_spec (gid j ek) : repair.Signer.repair_parcel x gid j ek ⦃ r => Refuses r .refused ⦄ := by
  unfold repair.Signer.repair_parcel
  simp only [repairable_spec h.keyed.row, bind_tc_ok]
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
end Rime.Mldsa87.MaskedForm.Tie.Sess
