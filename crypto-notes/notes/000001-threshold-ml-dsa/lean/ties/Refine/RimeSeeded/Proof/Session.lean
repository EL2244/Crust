import Refine.RimeSeeded.Proof.SessionModes
import Refine.Rime.Proof.Guards
/-! # session.rs and pair.rs: the steps of a signer -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

section
omit X
theorem _root_.Rime.Tie.Seeded.IsGroup.keyed {p} {y : group.Group} (h : IsGroup O p y g) : Keyed O y g :=
  ⟨h.row, h.gid, h.a, h.tr.trans (cut_take _ (by norm_num)).symm, h.steer, h.nonce, h.trials⟩
theorem narrow : ∀ ρ ∈ Estimates.rows, ρ.nb ≤ 12 := by decide +kernel
theorem _root_.Rime.Tie.Seeded.IsSigner.ready {p} (h : IsSigner O p x g a) : Ready O x g a :=
  ⟨h.1.keyed, h.2.i, h.2.root, h.2.pair, h.2.scaled, fun S s hs hi => spec_mono (h.2.rest S s hs hi) fun _ ⟨⟨u, e, b1, b2⟩, _⟩ => by
    have : (2 : ℤ) ^ ρ.nb ≤ 2 ^ 12 := pow_le_pow_right₀ (by norm_num) (narrow ρ h.1.row.mem)
    refine ⟨u, e, fun p hp k hk => ?_, fun p hp k hk => ?_⟩
    · have := b1 p hp k hk; push_cast at this ⊢; omega
    · have := b2 p hp k hk; push_cast at this ⊢; omega⟩
theorem matches_map {α β γ : Type} {r : Res α} {o : Option β} {w : Why} {P : α → β → Prop} {Q : α → γ → Prop} (f : β → γ)
    (h : Matches r o w P) (k : ∀ x, ∀ y ∈ o, P x y → Q x (f y)) : Matches r (o.map f) w Q := by
  cases o
  · exact h
  · obtain ⟨x, e, p⟩ := h
    exact ⟨x, e, k _ _ rfl p⟩
end
variable (O) in
/-- The relations on a signer's states. -/
def links (desk : Group (G φ κ) → coordinator.Session → Desk φ κ → Prop) : Links φ κ where
  offer := IsOffer
  committed g a c u := IsCommitted g a c u.1 (valuesAt O g a u.1 u.2)
  pending g a q salt y := ∃ hd S cms sum ctx msg, y = .reveal hd S cms sum ctx msg ∧ IsPending g a q (valuesAt O g a hd salt) y
  revealed g a r u z := IsRevealed g a r u.1 (valuesAt O g a u.1 u.2, z)
  flagged g a f u e := IsFlagged g a f u.1 (valuesAt O g a u.1 u.2) e
  desk := desk
variable {desk : Group (G φ κ) → coordinator.Session → Desk φ κ → Prop}
variable (O) in
/-- What read_reveal gives on a state of this signer. -/
def Read (desk : Group (G φ κ) → coordinator.Session → Desk φ κ → Prop) (g : Group (G φ κ)) (a : Held (G φ κ)) (u : Dig × Key) (b : Bytes)
    (r : Res session.Pending) : Prop :=
  ((∀ y : Req ρ (world φ κ), ¬ IsReveal a.i b y) → Refuses r .malformed) ∧
  ∀ hd S cms sum ctx msg, IsReveal (φ := φ) (κ := κ) a.i b (.reveal hd S cms sum ctx msg) → if hd ≠ u.1 then Refuses r .refused else
    Matches r (step O g a () (.reveal hd S cms sum ctx msg) ⟨none, some (u, .committed)⟩).1 .coordinator fun q _ =>
      (links O desk).pending g a q u.2 (.reveal hd S cms sum ctx msg)
theorem read_claim (h : Ready O x g a) {c} {u : Dig × Key} (hc : IsCommitted g a c u.1 (valuesAt O g a u.1 u.2)) (b : Slice U8) :
    session.Signer.read_reveal x c b ⦃ Read O desk g a u (bytes b.val) ⦄ := by
  obtain ⟨hd, salt⟩ := u
  refine spec_mono (read_reveal_spec h c b) fun r ⟨h1, h2⟩ => ⟨h1, fun hd' S cms sum ctx msg e => ?_⟩
  have := h2 _ _ _ _ _ _ e
  rw [hc.hd, hc.commit] at this
  by_cases d : hd' = hd
  swap; · rw [if_pos d]; rwa [if_neg fun w => d w.1] at this
  subst d
  rw [if_pos ⟨rfl, hc.owner, .inl hc.plain⟩] at this
  rw [if_neg (not_not.2 rfl)]
  have m := step_reveal O g a () hd' salt S cms sum ctx msg e.1 e.2.1
  dsimp only at m
  split_ifs at m this with f
  · obtain ⟨q, e', rfl, a1, a2, a3, a4, a5, a6⟩ := this
    rw [m.1]
    exact ⟨q, e', _, _, _, _, _, _, rfl, hc, e.1, a1, a2, a3, a4, a5, e.2.1, f, a6⟩
  · rw [m]; exact this
omit X in
theorem revealed_at {q salt hd S cms sum ctx msg} (hq : IsPending g a q (valuesAt O g a hd salt) (.reveal hd S cms sum ctx msg)) :
    let r := step O g a () (.reveal hd S cms sum ctx msg) ⟨none, some ((hd, salt), .committed)⟩
    r.1 = some (valuesAt O g a hd salt).sd ∧ r.2.1.other = some ((hd, salt), .revealed (sessionAt O g S cms sum ctx msg)) := by
  have m := step_reveal O g a () hd salt S cms sum ctx msg hq.2.1 hq.2.2.2.2.2.2.2.1
  dsimp only at m
  rwa [if_pos hq.2.2.2.2.2.2.2.2.1] at m
omit X in
/-- The claim on the seeds of a Sign request, from the picks that steering gave. -/
theorem on_seeds {u : Dig × Key} {c sd head} {r : Res (session.Flagged × alloc.vec.Vec U8)}
    (h : Matches r (signAt O g c sd) (signBlame O g.gid c sd) fun o p =>
      let f := flagsBy O g a c.S (labelAt O c.ssid p) (valuesAt O g a u.1 u.2) p
      bytes o.2.val = head ++ flagBytes f ∧ IsFlagged g a o.1 u.1 (valuesAt O g a u.1 u.2) ⟨c.S, labelAt O c.ssid p, keptBy p f⟩) :
    OnSeeds O (links O desk) g a u c sd head r := by
  have m := step_sign O g a () c u sd
  unfold OnSeeds
  dsimp only at m ⊢
  rw [m.1]
  exact matches_map _ h fun o p hp k => ⟨k.1, _, m.2 p hp, k.2⟩
theorem read_foreign (h : Ready O x g a) (c : session.Committed) (f : ¬ Owns g a c.owner) (b : Slice U8) :
    session.Signer.read_reveal x c b ⦃ Stops ⦄ := by
  refine spec_mono (read_reveal_spec h c b) fun r ⟨c1, c2⟩ => ?_
  by_cases n : ∀ y : Req ρ (world φ κ), ¬ IsReveal a.i (bytes b.val) y
  · exact .inl (c1 n)
  obtain ⟨y, e⟩ := Classical.not_forall_not.1 n
  cases y with
  | reveal =>
    have := c2 _ _ _ _ _ _ e
    rw [if_neg fun w => f w.2.1] at this
    exact .inr this
  | _ => cases e

theorem signs_at (hX : Computes φ O) (h : Ready O x g a) : Signs O (links O desk) x g a := by
  have := big; have := sizes ρ h.keyed.row.mem
  constructor
  · intro fresh
    refine spec_mono (offer_spec hX h fresh) ?_
    rintro ⟨o, m⟩ ⟨e1, e2⟩
    exact ⟨_, step_offer O g a _, e1, e2⟩
  · intro o hd b fresh ho
    refine spec_mono (commit_spec hX h o b fresh) fun r ⟨c1, c2⟩ => ⟨c1, fun hd' salt e => ?_⟩
    have := c2 _ _ e
    by_cases d : hd' = hd
    swap; · rw [if_pos d]; rwa [if_neg fun w => d (w.2.symm.trans ho.2)] at this
    subst d
    have m := step_commit O g a (seed fresh) hd' salt
    rw [if_pos (show IsOffer g a o hd' from ho)] at this
    rw [if_neg (not_not.2 rfl), m]
    dsimp only at this
    split_ifs at this ⊢
    exacts [this, this]
  · exact fun c u b hc => read_claim h hc b
  · rintro q salt hd S cms sum ctx msg ⟨_, _, _, _, _, _, -, -, -, s, -, -, e1, e2, -⟩
    exact ⟨(spec_ok _).2 s, (spec_ok _).2 (by simpa using e1), (spec_ok _).2 (by simpa using e2)⟩
  · rintro q salt hd S cms sum ctx msg k s c m ⟨_, _, _, _, _, _, e, hq⟩
    cases e
    refine spec_mono (reveal_spec hX h q hq k s c m) fun r hr => ?_
    have := revealed_at hq
    split_ifs at hr ⊢
    exacts [⟨_, hr, rfl⟩, ⟨_, this.1, _, this.2, hr⟩]
  · intro r u c b hr
    refine spec_mono (flag_on hX h hr b) fun z hz => ⟨fun l => hz.1 (by simpa using l), fun hd sd e => ?_⟩
    have := hz.2 hd sd e
    split_ifs at this ⊢
    exacts [this, on_seeds this]
  · rintro c ⟨hd, salt⟩ e b hc
    refine spec_mono (respond_to_spec hX h hc b) fun r hr => ⟨hr.1, fun hd' want l => ?_⟩
    have := hr.2 hd' want l
    rw [step_answer]
    by_cases d : hd = hd' ∧ (Finset.univ.filter (want ·)).card ≤ 4
    · obtain ⟨rfl, d'⟩ := d
      rw [if_pos ⟨rfl, d'⟩]
      rwa [if_neg (by simp; omega)] at this
    · rw [if_neg d]
      rwa [if_pos (by by_contra n; exact d ⟨(not_not.1 (not_or.1 n).1).symm, not_lt.1 (not_or.1 n).2⟩)] at this
  · refine ⟨fun c b => ⟨by rw [sign_other h]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩, wanted_other h c b⟩, ?_⟩
    rintro q salt _ k s c m other ⟨hd, S, cms, sum, ctx, msg, rfl, hq⟩
    unfold pair.Signer.reveal_and_sign
    refine spec_bind (early_spec hX h q hq k s c m other) fun r hr => ?_
    split_ifs at hr
    · subst hr; exact halts _ residual
    · subst hr; exact stops_on (.inr ⟨_, rfl, rfl⟩) _ residual
    · obtain ⟨z, w, b, rfl, -⟩ := hr
      refine try_ok _ _ ?_
      show (session.Signer.sign x z _ >>= _) ⦃ _ ⦄
      rw [sign_other h, bind_tc_ok]
      exact stops_on (.inr ⟨_, rfl, rfl⟩) _ residual
  · refine ⟨fun o b fresh f => ?_, fun c b f => read_foreign h c (not_owns f) b, fun q k s c m f => ?_, fun r b f => ?_,
      fun c b f => respond_foreign h c (not_owns f) b, fun r b f => ⟨?_, spec_mono (wanted_other h r b) fun _ => .inr⟩,
      fun q k s c m b f => spec_bind (early_foreign h q k (not_serves f) s c m b) fun _ e => stops_on e _ residual, fun c b f => ?_,
      fun q k s c m b f => spec_bind (early_foreign h q k (not_serves f) s c m b) fun _ e => stops_on e _ residual⟩
    · refine spec_mono (commit_spec hX h o b fresh) fun r ⟨c1, c2⟩ => ?_
      by_cases l : b.length = 96
      · have := c2 (fix 64 (bytes b.val)) (fix 32 ((bytes b.val).drop 64)) (by
          rw [bytes_fix _ (by simp at l ⊢; omega), bytes_fix_self _ (by simp at l ⊢; omega), List.take_append_drop])
        rw [if_neg fun w => not_owns f w.1] at this
        exact .inr this
      · have := c1 l
        split_ifs at this
        exacts [.inr this, .inl this]
    · unfold session.Signer.reveal
      exact spec_bind (under_spec h _ _) fun o ho => spec_ite (fun d => absurd (ho.1 d) (not_serves f)) fun _ =>
        (spec_ok _).2 (.inr ⟨_, rfl, rfl⟩)
    · rw [sign_other h]; exact refused'
    · unfold session.Signer.flag
      simp only [form_at h.keyed.row, shaped_at h.keyed.row, flags_ne, bind_tc_ok]
      exact spec_ite (fun _ => refused') fun _ => spec_bind (foreign_steer h r (not_owns f) b) fun _ e => stops_on e _ residual
    · refine spec_mono (read_pair_spec h c b (P := fun _ => Stops) (read_foreign h c (not_owns f))) fun r hr => ?_
      split_ifs at hr
      · exact .inl ⟨_, hr, rfl⟩
      obtain ⟨e, rfl, ⟨_, c, u⟩ | ⟨_, c, u⟩⟩ | ⟨q, w, rfl, ⟨_, c, u⟩ | ⟨_, c, u⟩, -⟩ := hr <;> cases c
      exacts [.inl ⟨_, rfl, u⟩, .inr ⟨_, rfl, u⟩]
  · exact ⟨fun f => spec_mono (open_offer_spec h f) fun _ e => ⟨_, e, rfl⟩, open_commit_spec h, commit_once_spec h,
      fun c b => ⟨bind_spec h c b, ask_plain_spec h c b⟩,
      fun c b f => ⟨read_open_spec h c (not_owns f) b, read_open_pair_spec h c (not_owns f) b⟩,
      fun q k s c m b f => ⟨open_reveal_spec h q k (not_serves f) s c m, open_both_spec h q k (not_serves f) s c m b⟩,
      fun c b f => open_sign_spec h c (not_owns f) b, fun c b f => ask_spec h c (not_owns f) b,
      fun q k s c m f => sign_once_spec h q k (not_serves f) s c m⟩
  · exact fun o => Sess.hedged_spec hX (form_at h.keyed.row) (by simp) o
      (spec_mono (owns_spec h _) fun _ e => e.trans ⟨fun c f => not_owns f c, fun c => not_not.1 fun d => c (not_and_or.1 d)⟩)
  · exact fun o hd c => ⟨fun f => not_owns f c.1, c.2 ▸ (bytes_fixed _ o.hd.property).symm⟩
  · intro c u b hc
    refine spec_mono (read_pair_spec h c b (P := Read O desk g a u) (read_claim h hc)) fun r hr => ?_
    split_ifs at hr ⊢
    · exact ⟨_, hr, rfl⟩
    obtain ⟨e, rfl, p1, p2⟩ | ⟨q, w, rfl, ⟨p1, p2⟩, e⟩ := hr
    · refine ⟨fun n => ?_, fun hd' S cms sum ctx msg y => ?_⟩
      · obtain ⟨_, c, u⟩ := p1 n
        cases c; exact ⟨_, rfl, u⟩
      · have := p2 _ _ _ _ _ _ y
        generalize (step O g a () _ _).1 = o at this ⊢
        split_ifs at this ⊢
        · obtain ⟨_, c, u⟩ := this; cases c; exact ⟨_, rfl, u⟩
        · cases o <;> obtain ⟨_, c, u⟩ := this <;> cases c
          exact ⟨_, rfl, u⟩
    · refine ⟨fun n => ?_, fun hd' S cms sum ctx msg y => ?_⟩
      · obtain ⟨_, c, _⟩ := p1 n
        cases c
      · have := p2 _ _ _ _ _ _ y
        generalize (step O g a () _ _).1 = o at this ⊢
        split_ifs at this ⊢
        · obtain ⟨_, c, u⟩ := this; cases c
        · cases o <;> obtain ⟨_, c, u⟩ := this <;> cases c
          exact ⟨_, rfl, u, e⟩
  · rintro q salt hd S cms sum ctx msg k s c m other ⟨_, _, _, _, _, _, e, hq⟩
    cases e
    have mr := revealed_at hq
    unfold pair.Signer.reveal_and_flag
    refine spec_bind (early_spec hX h q hq k s c m other) fun r hr => ?_
    by_cases d1 : ρ.t ≠ 2 ∨ other.length ≠ 48
    · rw [if_pos d1] at hr; subst hr
      exact try_err _ _ (by simp only [residual, if_pos d1]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
    by_cases d2 : dig k ≠ g.gid ∨ ¬ Approves s c m S ctx msg
    · rw [if_neg d1, if_pos d2] at hr; subst hr
      exact try_err _ _ (by simp only [residual, if_neg d1, if_pos d2]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
    simp only [if_neg d1, if_neg d2] at hr ⊢
    obtain ⟨z, w, b, rfl, z1, z2, z3⟩ := hr
    refine try_ok _ _ (spec_bind (flag_on hX h z2 _) fun y hy => ?_)
    have hy := hy.2 _ _ (by rw [deref_val]; exact z3)
    rw [if_neg (not_not.2 rfl)] at hy
    refine spec_mono (P₀ := fun r => _) ?_ fun r hr => ⟨_, mr.1, _, mr.2, on_seeds (u := (hd, salt)) hr⟩
    generalize signAt O g _ _ = o at hy ⊢
    cases o
    · obtain ⟨e, rfl, u⟩ := hy
      exact try_err _ _ (by simp only [residual]; exact (spec_ok _).2 ⟨_, rfl, u⟩)
    · obtain ⟨⟨fl, bits⟩, rfl, u⟩ := hy
      have lw := of_bytes z1; have lb := of_bytes u.1
      refine try_ok _ _ (spec_bind (pack_join_spec _ _ (by simp at lw lb ⊢; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, u.2⟩)
      rw [ho, bytes_append, deref_val, deref_val, z1, u.1]
end Signing

/-- The relations on a signer's states exist, for any relation on the coordinator's. -/
theorem signs [rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} (hX : Computes φ O)
    (desk : Group (G φ κ) → rime.coordinator.Session → Desk φ κ → Prop) : ∃ R : Links φ κ, R.desk = desk ∧
    ∀ p x g a, IsSigner O p x g a → Signs O R x g a :=
  ⟨Signing.links O desk, rfl, fun _ _ _ _ h => Signing.signs_at hX h.ready⟩
end Rime.Tie.Seeded
