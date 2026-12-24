import Refine.MoulinHelped.Core.Proof.Pick.Table
import Refine.MoulinHelped.Proof.Prepare.Ready
import Refine.MoulinHelped.Proof.Prepare.Rounds
open Common Refine.Moulin Moulin MoulinMajority
/-! # The three rounds of a batch past the commit point -/
noncomputable section
namespace Refine.Helped.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
open Moulin.Engine (nth)
variable {G : MoulinHelped.Setup} {X : Tables} {role : Role} {P : Type} {inst : prepare.Program P} {s : prepare.Prepare P} {H H' : Here G} {key : MoulinHelped.KeyInfo}
  {keep : MoulinHelped.OutputShares} {word : Vals} {told : ℕ → Option (ℕ → Fp)} {x : MoulinHelped.Cut G} {common : Bytes} {n : ℕ} {o : prepare.Outputs}

def sentL (H : Here G) (keep : MoulinHelped.OutputShares) (S : MoulinHelped.Outgoing G MoulinHelped.OutputShares) : Here G := H.sending (S.body keep) S.echo S.lists S.spread S.step
/-- What the deposit reads beside the ready batch. -/
structure Owed (X : Tables) (role : Role) (keep : MoulinHelped.OutputShares) (told : ℕ → Option (ℕ → Fp)) (c : committee.Task) (extra : alloc.vec.Vec U64 × alloc.vec.Vec U32)
    (H : Here G) : Prop where
  parts : owned c.parts.val = H.l.parts
  extraP : PointsP role extra.1.val H.l.task.macCount.1 (keep .macKeys)
  extraQ : PointsQ role extra.2.val H.l.task.macCount.2 (keep .macKeys)
  void : ∀ τ, told τ = none → keep (.nonce τ) = 0 ∧ keep (.cross τ) = 0 ∧ keep (.noise τ) = 0
  pad : role = .live → keep .pad = MoulinHelped.padOver H.l.party H.l.task.parties H.own.streams .online ∧ H.NamedAt X .online
theorem Owed.took {c extra} (h : Owed X role keep told c extra H) (n0 : H.l.n ≠ 0) (u) : Owed X role keep told c extra (H.afterAt X u x common) := by
  obtain ⟨a, -, b, k, e⟩ := afterAt_eq (X := X) x common n0 u
  have ok : (H.afterAt X u x common).own.streams = H.own.streams := by simp only [Here.own, b]
  refine ⟨by rw [e]; exact h.parts, by rw [e]; exact h.extraP, by rw [e]; exact h.extraQ, h.void, fun r => ⟨by rw [ok, e]; exact (h.pad r).1, fun j hj n => ?_⟩⟩
  rw [e] at hj
  simpa only [ok, Here.arcAt, a, e, if_true, Here.linkAt, Here.ridAt, if_neg n0] using (h.pad r).2 j hj n
/-- The frame past the commit point, after n replies. -/
structure Lately (X : Tables) (role : Role) (key : MoulinHelped.KeyInfo) (keep : MoulinHelped.OutputShares) (word : Vals) (told : ℕ → Option (ℕ → Fp)) (s : prepare.Prepare P)
    (o : prepare.Outputs) (H : Here G) (n : ℕ) : Prop where
  task : ∃ S K T, H.l.task = .batch S key ⟨K, 0, 0, T⟩
  link : H.l.n = n ∧ H.l.start = 0 ∧ H.l.attempts = 0 ∧ ¬ H.l.runBelow.isLeft
  ch : ∃ skew, ChannelIs role false skew s.early.ch H
  keyed : role = .live → H.Keyed
  key : PublicKeyIs s.key key.rho (X.ora (.a key.rho)) key.t
  params : ClassReads s.early.params (G.params H.l.task.committee)
  share : PointsP role (show alloc.vec.Vec U64 from s.share).val 2944 (keep .key)
  shareQ : PointsQ role (show alloc.vec.Vec U32 from s.share_q).val 1280 (keep .key)
  made : MadeAre role o.attempts.val H.l.task.attempts keep word told
  owed : Owed X role keep told s.early.task o.extra H
/-- The channel waits for the reply to the message that H holds. -/
structure Holding (X : Tables) (role : Role) (ch : channel.Channel) (H : Here G) : Prop where
  (waits : Waits X role ch H) (flies : Flies role H) (back : role = .live → H.ReadsBack X)
namespace Lately
variable (h : Lately X role key keep word told s o H n)
include h
theorem plain : H.l.task.slots = 0 ∧ H.l.task.receivers = ∅ ∧ H.l.task.holders = H.l.task.parties := by obtain ⟨S, K, T, e⟩ := h.task; rw [e]; exact ⟨rfl, rfl, rfl⟩
theorem sound : Sound H.l.task := h.ch.choose_spec.group.sound
theorem old : H.l.party ∈ H.l.task.parties := by have := mem_partiesOf.1 h.ch.choose_spec.member; rw [h.plain.2.1] at this; simpa using this
theorem fields : (n = 17 → H.l.fields = [.batched "load" (false, 2816)]) ∧
    (n = 18 → H.l.fields = [.echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]]) := by
  obtain ⟨S, K, T, e⟩ := h.task
  rw [MoulinHelped.Link.fields, if_pos h.link.2.2.1, h.link.1, e]; exact ⟨fun c => c ▸ rfl, fun c => c ▸ rfl⟩
theorem sent (S : MoulinHelped.Outgoing G MoulinHelped.OutputShares) (fs ls) (st : prepare.Stage P) :
    Lately X role key keep word told { s with early := { s.early with ch := { s.early.ch with fields := fs, listed := ls } }, stage := st } o (sentL H keep S) n :=
  ⟨h.task, h.link, h.ch.imp fun _ c => (c.sending ..).fields _ _, h.keyed, h.key, h.params, h.share, h.shareQ, h.made,
    ⟨h.owed.parts, h.owed.extraP, h.owed.extraQ, h.owed.void, h.owed.pad⟩⟩
theorem took (hn : n ≠ 0) {c : channel.Channel} {skew} (hc : ChannelIs role false skew c { H with l := H.linkAt X x common }) (u) (st : prepare.Stage P) :
    Lately X role key keep word told { s with early := { s.early with ch := c }, stage := st } o (H.afterAt X u x common) (n + 1) := by
  have n0 : H.l.n ≠ 0 := h.link.1 ▸ hn
  obtain ⟨a, -, -, k, e⟩ := afterAt_eq (X := X) x common n0 u
  have et : (H.afterAt X u x common).l.task = H.l.task := by rw [e]; rfl
  exact ⟨et ▸ h.task, by rw [e]; exact ⟨congrArg (· + 1) h.link.1, h.link.2⟩, ⟨skew, hc.afterAt n0 u⟩,
    fun r j hj hn => by rw [a]; exact h.keyed r j (et ▸ hj) (by rw [e] at hn; exact hn), h.key, et ▸ h.params, h.share, h.shareQ, et ▸ h.made,
    h.owed.took n0 u⟩
end Lately
theorem symbols_cut (t : MoulinHelped.Task G) (n : ℕ) (v : Vals) (z : ℕ) :
    MoulinHelped.codeword t.f (cut (n, 0) v) z = cut (t.groups n, 0) (MoulinHelped.codeword t.f (cut (n, 0) v) z) := by
  have := (groups_bounds t n).2
  funext g
  refine Prod.ext ?_ ?_
  · simp only [cut]; split
    · rfl
    · simp only [MoulinHelped.codeword, curve_at, Prod.fst_sum, Prod.fst_mul, cut]
      exact Finset.sum_eq_zero fun e _ => by rw [if_neg (by nlinarith), mul_zero]
  · simp [MoulinHelped.codeword, curve_at, cut, Prod.snd_sum]
theorem spread_cut {d} (hd : LandedIs role H.l d x common) (hk : H.l.task.slots = 0) {w n} (hf : H.l.fields = [.batched w (false, n)])
    (ho : H.l.last.entry H.l.party = cut (H.l.task.groups n, 0) (H.l.last.entry H.l.party)) (hm : H.l.party ∈ H.l.task.parties) :
    ∀ j ∈ H.l.task.parties, H.l.received x false j = cut (MoulinHelped.span (false, H.l.task.groups n)) (H.l.received x false j) := by
  intro j hj
  by_cases c : j = H.l.party
  · rw [c, handed_own hk]; exact ho
  · obtain ⟨q, hc, -⟩ := hd.cut
    rw [handed_spread hd.ok hc rfl rfl (hf ▸ List.mem_singleton_self _) (List.mem_filter.2 ⟨mem_olds.2 hj, by
      simpa [MoulinHelped.Field.targets, List.mem_erase_of_ne (Ne.symm c)] using mem_olds.2 hm⟩), ← Sign.span_one]
    exact Check.unpack_cut ..
theorem cut_cut (v : Vals) : cut (MoulinHelped.span (false, 2816)) (cut (2816, 0) v) = cut (2816, 0) v := by
  funext k; simp only [cut, MoulinHelped.span]; by_cases c : k < 2816 <;> simp [c]
/-- The own symbols of the spread, which a party keeps. -/
def OwnSymbols (role : Role) (own : alloc.vec.Vec U64) (H : Here G) : Prop := H.spread = true ∧ (role ≠ .follower →
  HoldsP own.val (H.l.task.groups 2816) (H.l.last.entry H.l.party) ∧ H.l.last.entry H.l.party = cut (H.l.task.groups 2816, 0) (H.l.last.entry H.l.party))
/-- The key less its mask is spread. c is the channel among the holders. -/
theorem load_spec (hr : role ≠ .replay) {c : channel.Channel} (hc : s.early.ch.narrow = ok c)
    (h : Lately X role key keep word told { s with early := { s.early with ch := c } } o H 17)
    (hm : PointsP role (show alloc.vec.Vec U64 from o.mask).val 2816 (keep .keyMask)) :
    prepare.Prepare.load (X := X.ext) inst s o ⦃ z => let H₂ := sentL H keep (loadSent H.l.task)
      bytes z.1.val = sentAt X role H₂ ((loadSent H.l.task).body keep) ∧ z.2.early.audit = s.early.audit ∧ ∃ o' own, z.2.stage = .Spread o' own ∧
      Lately X role key keep word told z.2 o' H₂ 17 ∧ Holding X role z.2.early.ch H₂ ∧ OwnSymbols role own H₂ ⦄ := by
  let _ := X.ext
  obtain ⟨skew, hch⟩ := h.ch
  have fl : (sentL H keep (loadSent H.l.task)).l.fields = [.batched "load" (false, 2816)] := h.fields.1 rfl
  have cd := Plain.coords
  unfold prepare.Prepare.load prepare.Prepare.load_loop
  simp only [hc, bind_tc_ok, Eng.take_secret, Std.uncurry_apply_pair, Moulin.secret_deref, Std.lift]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U64 => PointsP role v.val 2816 (keep .key - keep .keyMask)) ?_ fun pts hp => ?_
  · have sh := h.share
    unfold PointsP at *
    by_cases r : role = .follower
    · rw [if_pos r] at hm
      refine span_loop _ (fun _ (u : alloc.vec.Vec U64) => u.val = []) _ _ _ _ (by simp) hm (fun k _ _ _ _ hk => absurd hk (by simp [hm])) fun it it' u e I => ?_
      unfold prepare.Prepare.load_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos r]⟩
    · rw [if_neg r] at hm sh
      have m := hm.fps; have k := sh.fps
      refine span_loop _ (fun i (u : alloc.vec.Vec U64) => Fps u.val 2816 fun j => if j < i then (keep .key j).1 - (keep .keyMask j).1 else (keep .keyMask j).1)
        _ _ _ _ (by simp) (m.congr fun _ _ => by simp) (fun i it it' u _ hi e I => ?_) fun it it' u e I => ?_
      · have hi : i.val < 2816 := by simpa [m.1] using hi
        have := I.1
        unfold prepare.Prepare.load_loop.body
        simp only [e, bind_tc_ok, Moulin.secret_deref, Moulin.secret_deref_mut]
        refine spec_bind (fps_vec k i (by omega)) fun f hf => spec_bind (fps_vec I i hi) fun g hg => spec_bind (Circ.sub_spec _ _ _ _ hf hg) fun w hw => ?_
        step as ⟨_, back, _, hback⟩
        refine ⟨_, rfl, ?_⟩
        rw [hback, alloc.vec.Vec.set_val_eq]
        exact I.put (by simpa using hw) fun j _ c => by simp only [show j < i.val + 1 ↔ j < i.val by omega]
      · unfold prepare.Prepare.load_loop.body
        simp only [e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg r]; exact Fps.holds (I.congr fun j hj => if_pos (by simpa [m.1] using hj))⟩
  refine spec_bind (open_spread_spec (h := false) (L := fpLaws) X side_p hch (H' := sentL H keep (loadSent H.l.task)) rfl (w := "load") _ _
    (by rw [cd]; exact fl) (show _ = MoulinHelped.text "load" ++ [] by decide +kernel) _ (b := (loadSent H.l.task).body keep) (x := keep .key - keep .keyMask) (by omega)
    (by rw [cd]; rfl) (by rw [deref_val, cd]; exact Sign.role_p hp)) fun ⟨m, own⟩ ⟨q1, q2⟩ => ?_
  have fs : Flies role (sentL H keep (loadSent H.l.task)) := ⟨roundOk_session h.sound h.link.2.2.1 (.inl h.plain.2.1), fun r _ => ⟨by
      show H.l.n ≠ 0
      rw [h.link.1]; omega, h.keyed r⟩, fun f m _ j hj => by
      rw [fl, List.mem_singleton] at m; subst m; exact mem_olds.1 (List.mem_filter.1 hj).1, fun _ w y m j hj => by
      rw [fl, List.mem_singleton] at m; cases m
      exact (if_pos hj).trans (by rw [show (sentL H keep (loadSent H.l.task)).l.last.toCoordinator = difference keep from rfl, difference, cut_cut]; rfl)⟩
  have ch2 : ChannelIs role false skew c (sentL H keep (loadSent H.l.task)) := hch.sending ..
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (ch2.send_spec fs (fun _ => sized_of_values fun f m => by rw [fl, List.mem_singleton] at m; subst m; simp) q1)
    fun ⟨v, c1⟩ ⟨e1, e2⟩ => (spec_ok _).2 ?_
  dsimp only at e2; subst e2
  have en : (sentL H keep (loadSent H.l.task)).l.last.entry H.l.party = MoulinHelped.codeword H.l.task.f (difference keep) (G.point H.l.party) := if_pos h.old
  refine ⟨e1, rfl, _, own, rfl, ?_, ⟨⟨q1, by rw [fl]; simp⟩, fs, fun _ => back_of_spread X rfl h.plain.1⟩, rfl, fun r => ⟨?_, ?_⟩⟩
  · have := h.sent (loadSent H.l.task) m.1 m.2 .Ended
    exact ⟨this.task, this.link, this.ch, this.keyed, this.key, this.params, this.share, this.shareQ, ⟨this.made.count, this.made.beyond, this.made.attempts⟩,
      this.owed⟩
  · rw [if_neg r, cd] at q2; exact en ▸ holdsIn_p.1 q2
  · exact en.trans ((symbols_cut _ _ _ _).trans (congrArg _ en.symm))
theorem take_lands {early skew} {ch : channel.Channel} (hc : ChannelIs role early skew ch H) (hw : Waits X role ch H) (hf : Flies role H)
    (hn : H.l.n ≠ 0) {y : Slice U8} (hl : Lands X role H (unframe (bytes y.val)) x) : ∃ d c, channel.Channel.take (X := X.ext) ch y = ok (.Ok d, c) ∧
      LandedIs role H.l d x (unframe (bytes y.val)).1 ∧ ChannelIs role early skew c { H with l := H.linkAt X x (unframe (bytes y.val)).1 } := by
  obtain ⟨⟨r, c⟩, e, q, -⟩ := spec_imp_exists (hc.take_spec hf hw hn y)
  obtain ⟨d, rfl, a, b⟩ := Takes.lands q hl
  exact ⟨d, c, e, a, b⟩
/-- The reply to the spread: the own symbols go out as a list. A follower has no symbols, so any values l that fit stand for them. -/
theorem spread_step {own} (h : Lately X role key keep word told s o H 17) (hw : Holding X role s.early.ch H) (ho : OwnSymbols role own H)
    (hs : s.stage = .Spread o own) {y : Slice U8} (hl : Lands X role H (unframe (bytes y.val)) x) (u : Host) {l}
    (e : if role = .follower then (fit G.point H.l.task.parties H.l.task.f l).isSome = true else l = (H.landingAt X x (unframe (bytes y.val)).1).lst) :
    prepare.Prepare.step (X := X.ext) inst s y ⦃ r => r.2.early.audit = s.early.audit ∧ match fit G.point H.l.task.parties H.l.task.f l with
      | none => r.1 = .Err .Inconsistent ∧ r.2.stage = .Ended
      | some a => let H₂ := sentL (H.afterAt X u x (unframe (bytes y.val)).1) keep (listedSent H.l.task H.l.party a)
        ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = sentAt X role H₂ ((listedSent H.l.task H.l.party a).body keep) ∧ r.2.stage = .Listed o ∧
          Lately X role key keep word told r.2 o H₂ 18 ∧ Holding X role r.2.early.ch H₂ ∧ H₂.spread = false ⦄ := by
  let _ := X.ext
  obtain ⟨skew, hch⟩ := h.ch
  obtain ⟨d, c, et, hd, hc⟩ := take_lands hch hw.waits hw.flies (by rw [h.link.1]; omega) hl
  generalize (unframe (bytes y.val)).1 = common at *
  have f0 := h.fields.1 rfl
  have cd := Plain.coords
  have g := (groups_bounds H.l.task 2816).1
  have h1 := h.took (by omega) hc u .Ended
  have n0 : H.l.n ≠ 0 := by rw [h.link.1]; omega
  obtain ⟨-, -, -, k, el⟩ := afterAt_eq (X := X) x common n0 u
  have et' : (H.afterAt X u x common).l.task = H.l.task := by rw [el]; rfl
  have es' : (H.afterAt X u x common).l.party = H.l.party := by rw [el]; rfl
  have hc' := hc.afterAt n0 u
  unfold prepare.Prepare.step
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok, try_ok, Moulin.secret_deref, Std.lift]
  refine spec_bind (Pₘ := fun z => (fit G.point H.l.task.parties H.l.task.f l = none ∧ z = .Err .Inconsistent) ∨ ∃ a, ∃ v : alloc.vec.Vec U64,
    fit G.point H.l.task.parties H.l.task.f l = some a ∧ z = .Ok v ∧
      if role = .follower then v.val = [] else HoldsIn (m := MoulinHelped.modulus false) fpLaws false v.val (H.l.task.groups 2816) (a 0)) ?_ ?_
  · refine spec_mono (own_symbols_spec (h := false) (L := fpLaws) h.sound.wide side_p copies_p hc hd rfl rfl h.plain.1 h.plain.2.1 f0 (by omega) _
      fun r => by rw [deref_val]; exact holdsIn_p.2 (ho.2 r).1) fun z hz => ?_
    split_ifs at e hz ⊢ with r
    · obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 e
      obtain ⟨v, rfl, ev⟩ := hz
      exact .inr ⟨a, v, ea, rfl, ev⟩
    · have el : l = H.l.received x false := by rw [e]; simp only [Here.landingAt, ho.1, if_true]; rfl
      have := Sign.opened_cases (spread_cut hd h.plain.1 f0 (ho.2 r).2 h.old) hz
      rwa [← el] at this
  rintro _ (⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩) <;> simp only [ea, try_ok, try_err, residual_eq, bind_tc_ok]
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  let S := listedSent H.l.task H.l.party a
  have fs : (sentL (H.afterAt X u x common) keep S).l.fields = [.echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]] :=
    et' ▸ h1.fields.2 rfl
  have p0 : H.l.task.groups 0 = 0 := by have := (groups_bounds H.l.task 0).1; omega
  have own' (j) : (S.body keep).entry j = cat (H.l.task.groups 2816, 0) (a 0) 0 := by
    show (if _ ∈ _ then _ else _) = _
    rw [if_pos h.old, p0]
  refine spec_bind (symbol_form_spec (h := false) (L := fpLaws) side_p hc.group _) fun form hform => ?_
  rw [cd] at hform
  refine spec_bind (echo_spec (l := (sentL (H.afterAt X u x common) keep S).l) (w := "loaded") hc'.group (show _ = MoulinHelped.text "loaded" ++ [] by decide +kernel)
    (by rw [one_slice]; exact .cons hform .nil)) fun f hf => ?_
  refine spec_bind (entry_role (h := false) (L := fpLaws) side_p (role := role) (z := cat (H.l.task.groups 2816, 0) (a 0) 0) (by
    rw [deref_val]; split_ifs at hv ⊢
    · exact hv
    · exact HoldsIn.congr hv fun k hk => by rw [half_cat, if_pos (by simpa using hk)]) (by omega)) fun z ez => ?_
  have hf' : FieldIs (sentL (H.afterAt X u x common) keep S).l f (.echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]) := by
    have e1 : (sentL (H.afterAt X u x common) keep S).l.task = H.l.task := et'
    rwa [e1, h.plain.2.2] at hf
  refine spec_bind (message_one X fs hf' (b := S.body keep) fun r _ => by rw [ez r, Here.entryAt, echo_entry, own']) fun m hm => ?_
  have ok' : RoundOk (sentL (H.afterAt X u x common) keep S).l := roundOk_session h1.sound h1.link.2.2.1 (.inl h1.plain.2.1)
  have fl : Flies role (sentL (H.afterAt X u x common) keep S) := ⟨ok', fun r _ => ⟨by
      show (H.afterAt X u x common).l.n ≠ 0
      rw [h1.link.1]; omega, h1.keyed r⟩, fun f m _ j hj => by
      rw [fs, List.mem_singleton] at m; subst m; exact mem_olds.1 (List.mem_filter.1 hj).1, fun _ w y m => by rw [fs] at m; simp at m⟩
  have ch2 : ChannelIs role false skew c (sentL (H.afterAt X u x common) keep S) := hc'.sending ..
  refine spec_bind (ch2.send_spec fl (fun _ => sized_of_values fun f m => by rw [fs, List.mem_singleton] at m; subst m; simp) hm)
    fun ⟨w, c1⟩ ⟨e1, e2⟩ => (spec_ok _).2 ?_
  dsimp only at e2; subst e2
  refine ⟨rfl, w, rfl, e1, rfl, h1.sent S m.1 m.2 _, ⟨⟨hm, by rw [fs]; simp⟩, fl, fun _ => back_of_cut X ok' rfl
    (f := .echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]) (fs ▸ List.mem_singleton_self _) rfl nofun
    (by show (H.afterAt X u x common).l.party ∈ _; rw [es']; exact mem_olds.2 h.old) ?_⟩, rfl⟩
  rw [echo_entry, Sign.span_one]
  show (S.body keep).entry _ = cut _ ((S.body keep).entry _)
  rw [own']; funext k; simp only [cut, cat, MoulinHelped.span]; by_cases c : k < H.l.task.groups 2816 <;> simp [c]
/-- The reply to the list: the batch is ready. -/
theorem listed_step (hr : role ≠ .replay) (h : Lately X role key keep word told s o H 18) (hw : Holding X role s.early.ch H) (hq : H.spread = false)
    (hs : s.stage = .Listed o) {y : Slice U8} (hl : Lands X role H (unframe (bytes y.val)) x) (u : Host) :
    prepare.Prepare.step (X := X.ext) inst s y ⦃ r => r.2.early.audit = s.early.audit ∧ r.2.stage = .Ended ∧
      match fit G.point H.l.task.parties H.l.task.f (H.landingAt X x (unframe (bytes y.val)).1).lst with
      | none => r.1 = .Err .Inconsistent
      | some a => ∃ b v, r.1 = .Ok (.Done (some b) v) ∧ v.val = [] ∧ Sign.ReadyAs role (fun τ => (told τ).elim 0 (pubOf H.l.task)) b
          (H.afterAt X u x (unframe (bytes y.val)).1) keep (poolAt H.l.task key word told (X.ora (.a key.rho)) a) ∧
          Owed X role keep told r.2.early.task b.extra (H.afterAt X u x (unframe (bytes y.val)).1) ⦄ := by
  let _ := X.ext
  obtain ⟨skew, hch⟩ := h.ch
  obtain ⟨d, c, et, hd, hc⟩ := take_lands hch hw.waits hw.flies (by rw [h.link.1]; omega) hl
  generalize (unframe (bytes y.val)).1 = common at *
  have f0 := h.fields.2 rfl
  have cd := Plain.coords
  have h1 := h.took (by omega) hc u .Ended
  have n0 : H.l.n ≠ 0 := by rw [h.link.1]; omega
  obtain ⟨-, -, -, k, el⟩ := afterAt_eq (X := X) x common n0 u
  have et' : (H.afterAt X u x common).l.task = H.l.task := by rw [el]; rfl
  obtain ⟨rows, cuts⟩ := Sign.echo_rows (X := X) (h := false) (L := fpLaws) side_p hd hq f0
  unfold prepare.Prepare.step prepare.Prepare.ready
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok, try_ok, Moulin.secret_deref, Moulin.secret_new, Std.lift, bind_assoc_eq]
  refine spec_bind (gathered_spec h.sound.wide (t := H.l.task) hc.group _ (by omega) (cd ▸ rows)) fun z hz => ?_
  rw [cd] at hz
  rcases Sign.opened_cases cuts hz with ⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩ <;>
    simp only [ea, try_ok, try_err, residual_eq, bind_tc_ok, bind_assoc_eq, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨S, K, T, etk⟩ := h.task
  have h32 : H.l.task.attempts ≤ 32 := (IsBatch.attempts ⟨S, _, etk⟩ h.sound).2
  refine spec_bind (forward_each_spec _ (256 * 11) _ (holdsIn_p.1 hv).fps) fun s1 hs1 =>
    spec_bind (ready_loop_spec (s := { s with early := { s.early with ch := c }, stage := .Ended }) h.key h.params rfl h.made h32) fun at' ⟨l1, ha⟩ => ?_
  step as ⟨i2, h2⟩
  have sh := h.share; have sq := h.shareQ
  refine spec_bind (vec_from s.share i2 (by rw [h2]; simp)) fun s2 e2 => spec_bind (fp_to_vec s2) fun gram eg => ?_
  simp only [Eng.take_secret, bind_tc_ok, Std.uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind (hc.afterAt n0 u).rest_spec fun ch ⟨q1, _⟩ => ?_
  simp only [fips.PublicKey.impl.matrix, bind_tc_ok]
  refine spec_bind (Steer.new_spec h.key.1) fun table ht => ?_
  simp only [Fips.key_clone, bind_tc_ok, try_ok, Std.uncurry_apply_pair]
  refine (spec_ok _).2 ⟨rfl, rfl, _, _, rfl, rfl, ⟨⟨q1, h1.task, by rw [h1.link.1]; omega, h1.keyed, h.key, ht, h1.params, ?_, fun r => ?_,
    fun r => (if_neg r).mp sq⟩, l1.trans (by rw [et']), fun τ hτ => ?_, fun τ hτ => ?_⟩, h1.owed⟩
  · have a1 : Fps s1.val 2816 _ := Plain.slots_at (n := 11) hs1
    refine (Sign.holdsP_tab.1 (Fps.holds (x := ofP fun g => MoulinHelped.slot (poolAt H.l.task key word told (X.ora (.a key.rho)) a).maskedKey (g / 256) (g % 256))
      (a1.congr fun g hg => ?_))).below
    simp only [ofP, MoulinHelped.slot, poolAt]
    refine congrArg (ntt · _) (funext fun j => ?_)
    have := j.isLt
    simp only [cut]; rw [if_pos (by omega)]
  · have k := ((if_neg r).mp sh).fps
    have : i2.val = 2816 := by rw [h2]; have := k.1; scalar_tac
    show HoldsP gram.val _ _
    rw [eg, e2, this]; exact Fps.holds (((k.drop 2816).cast (by norm_num)).congr fun _ _ => rfl)
  · simp only [poolAt, h.made.beyond τ (et' ▸ hτ), Option.map_none]
  · have := ha τ hτ
    simp only [poolAt]
    generalize told τ = w at this
    generalize at'.val[τ] = b at this
    cases this with
    | none => exact .none
    | some q => exact .some q
end Refine.Helped.Prep
