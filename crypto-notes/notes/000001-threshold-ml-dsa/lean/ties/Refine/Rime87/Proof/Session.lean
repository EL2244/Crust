import Refine.Rime87.Proof.SessionModes
import Refine.Rime87.Proof.Guards
/-! # The claims on a party in a session -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess

section
omit X
theorem matches_mono {α β : Type} {r : Res α} {o : Option β} {w : Why} {P Q : α → β → Prop} (h : Matches r o w P)
    (f : ∀ x y, P x y → Q x y) : Matches r o w Q := by
  cases o
  · exact h
  · obtain ⟨x, e, p⟩ := h
    exact ⟨x, e, f _ _ p⟩
end
/-- What read_reveal gives on a state of this signer. -/
def Read (g : Group (G φ κ)) (a : Held (G φ κ)) (hd : Dig) (v : Masked.Values ρ) (b : Bytes) (r : Res session.Pending) : Prop :=
  ((∀ y : Masked.Req ρ (φ.world87 κ), ¬ IsReveal a.i b y) → Refuses r .malformed) ∧
  ∀ hd' S cms sum ctx msg, IsReveal (φ := φ) (κ := κ) a.i b (.reveal hd' S cms sum ctx msg) →
    if hd' ≠ hd then Refuses r .refused else if cms a.i ≠ v.commit then Refuses r .coordinator else
      Gives r fun q => IsPending g a q v (.reveal hd S cms sum ctx msg)
theorem read_claim (h : Ready O x g a) {c hd v} (hc : IsCommitted g a c hd v) (b : Slice U8) :
    session.Signer.read_reveal x c b ⦃ Read g a hd v (bytes b.val) ⦄ := by
  refine spec_mono (read_reveal_spec h c b) fun r ⟨h1, h2⟩ => ⟨h1, fun hd' S cms sum ctx msg e => ?_⟩
  have := h2 _ _ _ _ _ _ e
  rw [hc.hd, hc.commit] at this
  by_cases d : hd' = hd
  · rw [if_pos ⟨d, hc.owner, .inl hc.plain⟩] at this
    rw [if_neg (not_not.2 d)]
    by_cases f : cms a.i = v.commit
    · rw [if_pos f] at this
      obtain ⟨q, e', rfl, a1, a2, a3, a4, a5, a6⟩ := this
      rw [if_neg (not_not.2 f)]
      exact ⟨q, e', hc, e.1, a1, a2, a3, a4, a5, e.2.1, f, a6⟩
    · rw [if_pos f]; rwa [if_neg f] at this
  · rw [if_pos d]; rwa [if_neg fun w => d w.1] at this
omit X in
theorem OnAt.sign {α : Type} {b hd v c} {z : Res α} {P Q} {st : Model.Store ρ (φ.world87 κ)} (h : OnAt O g a hd v c b z P)
    (hs : st.revealed hd = some (v, c)) (f : ∀ sd x y, P sd x y → Q sd x y) : OnSign O g a st hd c b z Q := by
  refine ⟨h.1, fun hd' sd e => ?_⟩
  have := h.2 hd' sd e
  rw [session_sign O g a () st c hd v _ hs]
  split_ifs at this ⊢
  exacts [this, matches_mono this (f sd)]
/-- Reveal, and then a call f on the Sign request that refuses outside the mode μ. -/
theorem pair_claim {α β : Type} (hX : Computes φ O) (h : Ready O x g a) {q v hd S cms sum ctx msg}
    (hq : IsPending g a q v (.reveal hd S cms sum ctx msg)) {st : Model.Store ρ (φ.world87 κ)} (hs : st.committed hd = some v)
    (e : Array U8 64#usize) (s : U16) (c m other : Slice U8) (μ : Mode) (f : session.Revealed → Slice U8 → Result (Res α)) {P}
    (h1 : Form.mode ≠ μ → ∀ r b, f r b = ok (.Err .Refused))
    (h2 : Form.mode = μ → ∀ r c b, IsRevealed g a r hd (v, c) → f r b ⦃ z => OnAt O g a hd v c (bytes b.val) z fun _ => P ⦄)
    (k : alloc.vec.Vec U8 → core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res β)) {Q}
    (h3 : ∀ w y z, bytes w.val = v.sd.bytes → P y z → k w (.Continue y) ⦃ r => Gives r (Q · z) ⦄) (h4 : ∀ w e, k w (.Break (.Err e)) = ok (.Err e))
    (n : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) _ → Result (Res β))
    (h5 : ∀ z w b, n (.Continue (z, w, b)) = f z (alloc.vec.Vec.deref b) >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k w)
    (h6 : ∀ e, n (.Break (.Err e)) = ok (.Err e)) :
    (pair.Signer.reveal_early x q e s c m other >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= n) ⦃ r =>
      OnPair O μ g a st v (dig e = g.gid ∧ Approves s c m S ctx msg) (.reveal hd S cms sum ctx msg) hd other r Q ⦄ := by
  have mr := session_reveal O g a () st hd S cms sum ctx msg v hs hq.2.1 hq.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.1
  unfold OnPair
  refine spec_bind (early_spec hX h q hq e s c m other) fun r hr => ?_
  by_cases d1 : ρ.t ≠ 2 ∨ other.length ≠ 48
  · rw [if_pos d1] at hr; subst hr
    exact try_err _ _ (h6 _ ▸ (spec_ok _).2 ((if_pos d1).mpr ⟨_, rfl, rfl⟩))
  by_cases d2 : ¬ (dig e = g.gid ∧ Approves s c m S ctx msg)
  · rw [if_neg d1, if_pos d2] at hr; subst hr
    exact try_err _ _ (h6 _ ▸ (spec_ok _).2 ((if_neg d1).mpr ((if_pos (.inl d2)).mpr ⟨_, rfl, rfl⟩)))
  simp only [if_neg d1, if_neg d2] at hr ⊢
  obtain ⟨z, w, b, rfl, z1, z2, z3⟩ := hr
  refine try_ok _ _ ?_
  rw [h5]
  by_cases md : Form.mode = μ
  swap
  · rw [h1 md, bind_tc_ok]
    exact try_err _ _ (h4 _ _ ▸ (spec_ok _).2 ((if_pos (.inr md)).mpr ⟨_, rfl, rfl⟩))
  simp only [if_neg (not_or.2 ⟨d2, not_not.2 md⟩)]
  refine spec_bind (h2 md z _ _ z2) fun y hy => ?_
  have hy := hy.2 _ _ (by rw [deref_val]; exact z3)
  rw [if_neg (not_not.2 rfl), ← session_sign O g a () _ _ hd v _ mr.2] at hy
  generalize (runAs O a () (Model.session g a.toShare (.sign hd _) _)).1 = o at hy ⊢
  cases o
  · obtain ⟨e, rfl, u⟩ := hy
    exact try_err _ _ (h4 _ _ ▸ (spec_ok _).2 ⟨_, mr.2, _, rfl, u⟩)
  · obtain ⟨y, rfl, u⟩ := hy
    exact try_ok _ _ (spec_mono (h3 w y _ z1 u) fun r hr => ⟨_, mr.2, hr⟩)
end Sess

/-- All claims on a session, for relations that read the states as SessionLinks does. -/
theorem signs (hX : Computes φ O) (R : Links φ κ) (h1 : R.offer = IsOffer) (h2 : R.committed = IsCommitted)
    (h3 : R.pending = IsPending) (h4 : R.revealed = IsRevealed) (h5 : R.flagged = IsFlagged O) (h : Ready O x g a) (st : Model.Store ρ (φ.world87 κ)) :
    Signs O R x g a st := by
  constructor <;> try simp only [h1, h2, h3, h4, h5]
  · intro fresh
    refine spec_mono (offer_spec hX h fresh) ?_
    rintro ⟨o, m⟩ ⟨e1, e2⟩
    exact ⟨_, session_offer O g a st _, e1, e2⟩
  · intro o hd b fresh ho hs
    refine spec_mono (commit_spec hX h o b fresh) fun r ⟨c1, c2⟩ => ⟨c1, fun hd' salt e => ?_⟩
    have := c2 _ _ e
    by_cases d : hd' = hd
    swap; · rw [if_pos d]; rwa [if_neg fun w => d (w.2.symm.trans ho.2)] at this
    subst d
    have m := session_commit O g a st (seed fresh) hd' salt hs
    rw [if_pos ho] at this
    rw [if_neg (not_not.2 rfl)]
    dsimp only at m this
    split_ifs at m this
    · obtain ⟨z, e, p1, p2, p3⟩ := this
      rw [m.1]
      exact ⟨z, e, p1, p2, _, m.2, p3⟩
    · rw [m]; exact this
  · exact fun c hd v b hc => read_claim h hc b
  · rintro q v hd S cms sum ctx msg ⟨-, -, s, -, -, e1, e2, -⟩
    exact ⟨(spec_ok _).2 s, (spec_ok _).2 (by simpa using e1), (spec_ok _).2 (by simpa using e2)⟩
  · intro q v hd S cms sum ctx msg k s c m hq hs
    refine spec_mono (reveal_spec hX h q hq k s c m) fun r hr => ?_
    have := session_reveal O g a () st hd S cms sum ctx msg v hs hq.2.1 hq.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.1
    split_ifs at hr ⊢
    exacts [⟨_, this.1, _, this.2, hr⟩, ⟨_, hr, rfl⟩]
  · rintro r hd ⟨v, c⟩ b hr hs
    by_cases md : Form.mode = .plain
    · exact spec_mono (sign_on hX h md hr b) fun z hz => (if_neg (not_not.2 md)).mpr (hz.sign hs fun _ _ _ p => p.1)
    · rw [sign_other h md]; exact (spec_ok _).2 ((if_pos md).mpr ⟨_, rfl, rfl⟩)
  · rintro r hd ⟨v, c⟩ b hr hs
    by_cases md : Form.mode = .flags
    · exact spec_mono (flag_on hX h md hr b) fun z hz => (if_neg (not_not.2 md)).mpr (hz.sign hs fun _ _ _ p => p)
    · rw [flag_other h md]; exact (spec_ok _).2 ((if_pos md).mpr ⟨_, rfl, rfl⟩)
  · exact fun c hd y b hc => respond_to_spec hX h hc b
  · rintro r hd ⟨v, c⟩ b hr hs
    by_cases md : Form.mode = .wanted
    · exact spec_mono (wanted_on hX h md hr b) fun z hz => (if_neg (not_not.2 md)).mpr
        ⟨hz.1, fun b' want e => (hz.2 b' want e).sign hs fun _ _ _ p => p⟩
    · exact spec_mono (wanted_other h md r b) fun z hz => (if_pos md).mpr hz
  · refine ⟨fun o b fresh f => ?_, fun c b f => ?_, fun q k s c m f => ?_, fun r b f => ?_,
      fun c b f => respond_foreign h c (not_owns f) b, fun r b f => ⟨?_, wanted_foreign h r (not_owns f) b⟩,
      fun q k s c m b f => spec_bind (early_foreign h q k (not_serves f) s c m b) fun _ e => stops_on e _ Sess.residual, fun c b f => ?_,
      fun q k s c m b f => spec_bind (early_foreign h q k (not_serves f) s c m b) fun _ e => stops_on e _ Sess.residual⟩
    · refine spec_mono (commit_spec hX h o b fresh) fun r ⟨c1, c2⟩ => ?_
      by_cases l : b.length = 96
      · have := c2 (fix 64 (bytes b.val)) (fix 32 ((bytes b.val).drop 64)) (by
          rw [bytes_fix _ (by simp at l ⊢; omega), bytes_fix_self _ (by simp at l ⊢; omega), List.take_append_drop])
        rw [if_neg fun w => not_owns f w.1] at this
        exact .inr this
      · have := c1 l
        split_ifs at this
        exacts [.inr this, .inl this]
    · refine spec_mono (read_reveal_spec h c b) fun r ⟨c1, c2⟩ => ?_
      by_cases n : ∀ y : Masked.Req ρ (φ.world87 κ), ¬ IsReveal a.i (bytes b.val) y
      · exact .inl (c1 n)
      obtain ⟨y, e⟩ := Classical.not_forall_not.1 n
      cases y with
      | reveal =>
        have := c2 _ _ _ _ _ _ e
        rw [if_neg fun w => not_owns f w.2.1] at this
        exact .inr this
      | _ => cases e
    · unfold session.Signer.reveal
      exact spec_bind (serves_key h k _) fun o ho => spec_ite (fun d => absurd (ho.1 d) (not_serves f)) fun _ =>
        (spec_ok _).2 (.inr ⟨_, rfl, rfl⟩)
    · unfold session.Signer.sign
      simp only [form_at h.keyed.row, shaped_at h.keyed.row, masked_ne, bind_tc_ok]
      exact spec_ite (fun _ => refused') fun _ => spec_bind (foreign_steer h r (not_owns f) b) fun _ e => stops_on e _ Sess.residual
    · unfold session.Signer.flag
      simp only [form_at h.keyed.row, shaped_at h.keyed.row, flags_ne, bind_tc_ok]
      exact spec_ite (fun _ => refused') fun _ => spec_bind (foreign_steer h r (not_owns f) b) fun _ e => stops_on e _ Sess.residual
    · refine spec_mono (read_pair_spec h c b (P := fun _ => Stops) fun s => spec_mono (read_reveal_spec h c s) fun r ⟨c1, c2⟩ => ?_) fun r hr => ?_
      · by_cases n : ∀ y : Masked.Req ρ (φ.world87 κ), ¬ IsReveal a.i (bytes s.val) y
        · exact .inl (c1 n)
        obtain ⟨y, e⟩ := Classical.not_forall_not.1 n
        cases y with
        | reveal =>
          have := c2 _ _ _ _ _ _ e
          rw [if_neg fun w => not_owns f w.2.1] at this
          exact .inr this
        | _ => cases e
      · split_ifs at hr
        · exact .inl ⟨_, hr, rfl⟩
        obtain ⟨e, rfl, ⟨_, c, u⟩ | ⟨_, c, u⟩⟩ | ⟨q, w, rfl, ⟨_, c, u⟩ | ⟨_, c, u⟩, -⟩ := hr <;> cases c
        exacts [.inl ⟨_, rfl, u⟩, .inr ⟨_, rfl, u⟩]
  · exact ⟨fun f => spec_mono (open_offer_spec h f) fun _ e => ⟨_, e, rfl⟩, open_commit_spec h, commit_once_spec h,
      fun c b => ⟨bind_spec h c b, ask_plain_spec h c b⟩,
      fun c b f => ⟨read_open_spec h c (not_owns f) b, read_open_pair_spec h c (not_owns f) b⟩,
      fun q k s c m b f => ⟨open_reveal_spec h q k (not_serves f) s c m, open_both_spec h q k (not_serves f) s c m b⟩,
      fun c b f => open_sign_spec h c (not_owns f) b, fun c b f => ask_spec h c (not_owns f) b,
      fun q k s c m f => sign_once_spec h q k (not_serves f) s c m, parcel_spec h⟩
  · exact fun o => hedged_spec hX (form_at h.keyed.row) (by unfold formName; split <;> simp) o
      (spec_mono (owns_spec h _) fun _ e => e.trans ⟨fun c f => not_owns f c, fun c => not_not.1 fun d => c (not_and_or.1 d)⟩)
  · exact fun o hd c => ⟨fun f => not_owns f c.1, c.2 ▸ (bytes_fixed _ o.hd.property).symm⟩
  · intro c hd v b hc
    refine spec_mono (read_pair_spec h c b (P := Read g a hd v) (read_claim h hc)) fun r hr => ?_
    split_ifs at hr ⊢
    · exact ⟨_, hr, rfl⟩
    obtain ⟨e, rfl, p1, p2⟩ | ⟨q, w, rfl, ⟨p1, p2⟩, e⟩ := hr
    · refine ⟨fun n => ?_, fun hd' S cms sum ctx msg y => ?_⟩
      · obtain ⟨_, c, u⟩ := p1 n
        cases c; exact ⟨_, rfl, u⟩
      · have := p2 _ _ _ _ _ _ y
        split_ifs at this ⊢ <;> obtain ⟨_, c, u⟩ := this <;> cases c <;> exact ⟨_, rfl, u⟩
    · refine ⟨fun n => ?_, fun hd' S cms sum ctx msg y => ?_⟩
      · obtain ⟨_, c, _⟩ := p1 n
        cases c
      · have := p2 _ _ _ _ _ _ y
        split_ifs at this ⊢ <;> obtain ⟨_, c, u⟩ := this <;> cases c
        exact ⟨_, rfl, u, e⟩
  · intro q v hd S cms sum ctx msg k s c m other hq hs
    have := big
    refine pair_claim hX h hq hs k s c m other .plain _ (sign_other h) (fun md _ _ b hr => sign_on hX h md hr b) _ (fun w y z z1 u => ?_)
      (fun _ => Sess.residual) _ (fun _ _ _ => rfl) Sess.residual
    have lw := of_bytes z1
    refine spec_bind (pack_join_spec _ _ (by simp at lw ⊢; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    beta_reduce
    rw [ho, bytes_append, deref_val, deref_val, z1, u.1]
  · intro q v hd S cms sum ctx msg k s c m other hq hs
    have := big; have := sizes ρ h.keyed.row.mem
    refine pair_claim hX h hq hs k s c m other .flags _ (flag_other h) (fun md _ _ b hr => flag_on hX h md hr b) _ (fun w y z z1 u => ?_)
      (fun _ => Sess.residual) _ (fun _ _ _ => rfl) Sess.residual
    obtain ⟨fl, bits⟩ := y
    have lw := of_bytes z1; have lb := of_bytes u.1
    refine spec_bind (pack_join_spec _ _ (by simp at lw lb ⊢; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, u.2⟩
    rw [ho, bytes_append, deref_val, deref_val, z1, u.1]
end Rime.Mldsa87.MaskedForm.Tie
