import Refine.RimeStamped.Proof.SessionSign
/-! # The claims on a party in a session, and on the verifier -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
omit X in
theorem not_owns {o : session.Owner} (h : Foreign o g a) : ¬ Owns g a o := fun c => h.elim (· c.1) (· c.2)
omit X in
theorem not_serves {k : Array U8 64#usize} {o : session.Owner} (h : dig k ≠ g.gid ∨ Foreign o g a) : ¬ (dig k = g.gid ∧ Owns g a o) :=
  fun c => h.elim (· c.1) (not_owns · c.2)
/-- All claims on a session, for relations that read the states as SessionLinks does. -/
theorem signs (hX : Computes φ O) (R : Links φ κ) (h1 : R.offer = IsOffer) (h2 : R.drawn = IsDrawn) (h3 : R.bound = IsBound)
    (h4 : R.asked = IsAsked O) (h : Ready O x g a) : Signs O R x g a := by
  constructor <;> try simp only [h1, h2, h3, h4]
  · intro fresh
    refine spec_mono (offer_spec hX h fresh) ?_
    rintro ⟨o, m⟩ ⟨e1, e2⟩
    exact ⟨_, by rw [step_offer]; rfl, e1, e2⟩
  · exact fun o hd b fresh ho => commit_spec hX h o ho b fresh
  · exact fun w k b hw => bind_spec h w hw b
  · exact fun w k c b hw => ask_spec hX h w hw b
  · exact fun q k c y hq => ⟨(spec_ok _).2 hq.bound.1.set, (spec_ok _).2 (by simpa using hq.ctx), (spec_ok _).2 (by simpa using hq.msg)⟩
  · intro q k c y n s e m hq
    refine spec_mono (sign_spec hX h hq n s e m) fun r hr => ?_
    split_ifs at hr ⊢
    · refine ⟨replyAt O g a k c y, ?_, hr⟩
      rw [step_sign O g a () k c y hq.short hq.most, if_pos ⟨hq.opens, hq.passes⟩]
      unfold replyAt
      split <;> rfl
    · exact hr
  · exact ⟨fun o b fresh f => commit_foreign h o (not_owns f) b fresh, fun w b f => bind_foreign h w (not_owns f) b,
      fun w b f => ask_foreign h w (not_owns f) b, fun q n s e m f => sign_once_foreign h q n (not_serves f) s e m⟩
  · exact ⟨other_commit h, ask_plain_spec h, fun c b => ⟨other_pair h c b, fun f => other_read h c (not_owns f) b⟩,
      fun q n s c m b f => ⟨other_reveal h q n (not_serves f) s c m,
        spec_bind (early_foreign h q n (not_serves f) s c m b) fun _ e => stops_on e _ Sess.residual,
        spec_bind (early_foreign h q n (not_serves f) s c m b) fun _ e => stops_on e _ Sess.residual⟩,
      other_signs h, fun c b f => other_respond h c (not_owns f) b, fun f => spec_mono (open_offer_spec h f) fun _ e => ⟨_, e, rfl⟩,
      open_commit_spec h, fun c b f => ⟨read_open_spec h c (not_owns f) b, read_open_pair_spec h c (not_owns f) b⟩,
      fun q n s c m b f => ⟨open_reveal_spec h q n (not_serves f) s c m, open_both_spec h q n (not_serves f) s c m b⟩,
      fun c b f => open_sign_spec h c (not_owns f) b, parcel_spec h⟩
  · exact fun o => hedged_spec hX h.keyed.row.form ⟨nofun, nofun⟩ o
      (spec_mono (owns_spec h _) fun _ e => e.trans ⟨fun c f => not_owns f c, fun c => not_not.1 fun d => c (not_and_or.1 d)⟩)
  · refine fun q k c y hq => spec_mono (stays_spec hX h _ hq.bound.1.tk) fun r e => ?_
    show r = 0#u8 ↔ quits a k = true
    rw [UScalar.eq_equiv, e]; cases quits a k <;> simp
  · exact fun o hd c => ⟨fun f => not_owns f c.1, c.2 ▸ (bytes_fixed _ o.hd.property).symm⟩
theorem verifies (hX : Computes φ O) : Verifies O := fun pk ctx msg sig => by
  have := big
  have e1 : content.STAMP.val = 66 := by unfold content.STAMP; rfl
  have e2 : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
  unfold once.verify_stamped
  step as ⟨i, hi⟩
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ⟨nofun, fun w => absurd (by have := w.1; scalar_tac) d⟩
  have ls : sig.val.length = 66 + 4627 := by scalar_tac
  refine spec_bind (show content.CONTEXT ⦃ z => z.val = 189 ⦄ by unfold content.CONTEXT content.STAMP; step*) fun m hm =>
    spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨nofun, fun w => absurd (by have := w.2.1; scalar_tac) c⟩
  have lc : ctx.val.length ≤ 189 := by scalar_tac
  step as ⟨s, hs', _⟩
  refine spec_bind (pack_join_spec _ _ (by scalar_tac)) fun v hv => ?_
  step as ⟨t, ht, lt⟩
  refine spec_mono (hX.stock _ _ _ _ _) fun r hr => hr.trans ?_
  rw [deref_val, hv, bytes_append, hs', ht, e1, List.slice, bytes_take, List.drop_zero, bytes_drop]
  exact ⟨fun w => ⟨ls, lc, w⟩, fun w => w.2.2⟩
end Rime.Mldsa87.StampedTie
