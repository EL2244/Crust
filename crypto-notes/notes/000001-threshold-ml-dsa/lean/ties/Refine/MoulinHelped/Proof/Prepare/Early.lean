import Refine.MoulinHelped.Proof.Engine.Shows
import Refine.MoulinHelped.Proof.Prepare.Rounds
import Refine.MoulinHelped.Proof.Rounding.Draw
import Refine.MoulinHelped.Proof.Task.Spec
open Common Refine.Moulin MoulinHelped
/-! # The frame of a batch before the commit point: taking a reply, sending a message, and the commit -/
noncomputable section
namespace Refine.Helped.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {P : Type} {inst : prepare.Program P} {s : prepare.Prepare P} {H H' : Here G} {key : KeyInfo}
  {e : prepare.Early} {x : Cut G} {common : Bytes}

/-- The session keys stand, but at a party before its first reply. -/
def keysStand (role : Role) (H : Here G) : Bool := !(role = .live ∧ H.l.n = 0)
/-- The frame waits for a reply before the commit point. -/
structure Waiting' (X : Tables) (role : Role) (key : KeyInfo) (e : prepare.Early) (H : Here G) : Prop extends EarlyBut X role e H where
  batch : IsBatch H.l.task key
  ch : ChannelIs role (keysStand role H) 0 e.ch H
  waits : Waits X role e.ch H
  flies : Flies role H
  back : role = .live → H.ReadsBack X
  quiet : H.spread = false
  bound : H.l.n < lockAt H.l.task
theorem Waiting'.fields (h : Waiting' X role key e H) : H.l.fields = H.l.task.rounds.getD H.l.n [] := by rw [Link.fields, if_pos h.early.2.1]
theorem reply_old (h : Took X H x common H') (l : H.past.length = H.l.n) {m : ℕ} (hm : m ≤ H.l.n) (h0 : 0 < m) : H'.reply m = H.reply m := by
  simp only [Here.reply, h.past, List.reverse_cons]; rw [List.getD_append _ _ _ _ (by simp; omega)]
theorem reply_new (h : Took X H x common H') (l : H.past.length = H.l.n) : H'.reply (H.l.n + 1) = (H.landingAt X x common).r := by
  simp only [Here.reply, h.past, List.reverse_cons]; rw [List.getD_append_right _ _ _ _ (by simp [l])]; simp [l]
theorem keys_next (h : Waiting' X role key e H) {p} (hx : H.l.cut common p = some x) (o) : (nextAt X role H o x common).keys = H.keys := by
  by_cases c : H.l.n = 0
  · unfold nextAt; split
    · rfl
    · funext i
      have := keys_first X h.ch.group.sound h.ch.member c h.early.2.1 hx o i
      obtain ⟨S, K, et⟩ := h.batch
      rwa [if_neg (by rw [et]; simp [greeted])] at this
  · exact ((took_next role H o x common).kept c).2.1
/-- The frame after a reply, where the channel, the dithers and the audit have moved on. -/
theorem early_next (h : Waiting' X role key e H) {p} (hx : H.l.cut common p = some x) (o) {e' : prepare.Early} (ht : e'.task = e.task)
    (hp : e'.params = e.params) (hs : e'.seeds = e.seeds) (hw : e'.dithers.widths = e.dithers.widths)
    (hc : ChannelIs role true 0 e'.ch (nextAt X role H o x common))
    (h1 : if H.l.n = 0 then e'.dithers.session = e'.ch.session else e'.dithers.session = e.dithers.session)
    (h2 : if H.l.n = 1 then bytes e'.dithers.salt.val = x.word ∧ x.word.length = 64 else e'.dithers.salt = e.dithers.salt)
    (h3 : if H.l.n = 2 then AuditIs e'.audit H.l.task (H.landingAt X x common).r else e'.audit = e.audit) :
    EarlyIs X role e' (nextAt X role H o x common) := by
  have T := took_next (X := X) role H o x common
  have ks := keys_next h hx o
  have nm : (nextAt X role H o x common).Named X := by
    unfold nextAt; split
    · exact replay_named H x common
    · by_cases c : H.l.n = 0
      · exact named_first h.ch.group.sound c o
      · exact (h.named c).afterAt c o
  have d1 : H.l.n = 1 → (nextAt X role H o x common).dith = fun c => H.seeds[c]?.elim 0 fun s =>
      ditherOf H.l.task.roundingRow (nth fun j : Fin 8 => X.gOf "dither" (s :: (H.linkAt X x common).dither c ++ [le 2 j])) := fun c => by
    rw [nextAt, if_neg (by omega)]; simp [Here.afterAt, Here.tailAt, Here.landingAt, c]; rfl
  generalize nextAt X role H o x common = H' at *
  have n1 := T.n; have lk := T.link; have pl := h.early.2.2.2
  have sid : H.l.n ≠ 0 → H'.l.sid = H.l.sid := fun c => by rw [lk]; exact if_neg c
  have nu : H'.l.ditherSalt = if H.l.n = 1 then x.word else H.l.ditherSalt := by rw [lk]; rfl
  have au : H'.l.audited = if H.l.n = 2 then (H.landingAt X x common).r.audited else H.l.audited := by rw [lk]; rfl
  refine ⟨⟨by rw [ht, T.t, lk]; exact h.task, by rw [hp, T.t]; exact h.params, ⟨by rw [lk]; exact h.early.1, by rw [lk]; exact h.early.2.1,
    by rw [lk]; exact h.early.2.2.1, by rw [T.past, n1, List.length_cons, pl]⟩, by rw [hs, T.seeds]; exact h.seeds,
    by rw [T.seeds, T.t, T.party]; exact h.seedsSized, fun _ => ?_, fun c => ?_, by rw [hw, T.t]; exact h.widths, fun _ => nm,
    fun r j hj hn => by rw [ks]; exact h.keyed r j (T.t ▸ hj) (T.party ▸ hn), fun c => ?_, fun c => ?_, by rw [lk]; exact h.long⟩, hc⟩
  · split at h1
    · rw [h1]; exact hc.session (by omega)
    · next c => rw [h1, sid c]; exact h.session c
  · rw [nu]; split at h2
    · next c => rw [if_pos c]; exact h2
    · next c' => rw [if_neg c', h2]; exact h.salt (by omega)
  · by_cases c1 : H.l.n = 1
    · rw [d1 c1, T.seeds, T.t, lk]; rfl
    · rw [T.dith c1, h.dith (by omega), T.seeds, T.t]
      simp only [Link.dither, sid (by omega), nu, if_neg c1, T.t, T.party]
  · rw [au, T.t]; split at h3
    · next c2 => have := reply_new T pl; rw [c2] at this; rw [if_pos c2, this]; exact ⟨h3, rfl⟩
    · next c2 => rw [if_neg c2, h3, reply_old T pl (by omega) (by omega)]; exact h.audit (by omega)
theorem Lands.cut {y} (h : Lands X role H y x) : ∃ p, H.l.cut y.1 p = some x := by
  cases role
  · exact ⟨_, Here.cut_of_test X H h⟩
  · exact ⟨_, h⟩
  · exact h.2
theorem derive_next (h : Waiting' X role key e H) (n0 : H.l.n = 0) {y o} (l : Lands X role H y x) {c : channel.Channel}
    (hc : ChannelIs role (keysStand role H) 0 c { H with l := H.linkAt X x y.1 }) :
    channel.Channel.derive_session_keys (X := X.ext) c ⦃ c1 => ChannelIs role true 0 c1 (nextAt X role H o x y.1) ⦄ := by
  have T := took_next (X := X) role H o x y.1
  have ks := keys_next h l.cut.choose_spec o
  have lk := T.link
  cases role with
  | live =>
    rw [show keysStand .live H = false by simp [keysStand, n0]] at hc
    have hc' : ChannelIs .live false 0 c (nextAt X .live H o x y.1) :=
      hc.congr T.t T.party (by rw [lk]) (by rw [lk]) (by rw [lk]) (by rw [lk]) ks (by simp)
    refine spec_mono (hc'.derive_live (by rw [T.n]; omega) fun j hj => ⟨?_, ?_⟩) fun _ q => q.1
    · rw [T.t, T.party] at hj
      rw [ks]; exact h.keyed rfl j (partners_sub hj) fun e => h.ch.group.sound.partners_nodup.2 (e ▸ hj)
    · rw [T.t, T.party] at hj
      have hj' : j ∈ (H.linkAt X x y.1).task.partners (H.linkAt X x y.1).party := hj
      simp only [nextAt, reduceCtorEq, false_and, if_false, Here.afterAt, Here.tailAt, Here.landingAt, n0, if_true, Here.keyedAt, if_pos hj']
      rfl
  | replay =>
    rw [hc.derive_other (by simp), spec_ok, nextAt, if_pos ⟨rfl, n0⟩]
    exact hc.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
  | follower =>
    rw [hc.derive_other (by simp), spec_ok]
    have := (hc.erase.congr T.t T.party (by rw [lk]) (by rw [lk]) (by rw [lk]) (by rw [lk]) ks (by simp))
    exact ⟨this.group, this.member, this.me, this.session, this.view, this.round, this.small, this.keys, this.own, fun a => absurd rfl a,
      fun _ => hc.erased (.inl rfl), this.tail⟩
/-- What taking a reply gives. -/
def Landing' (X : Tables) (role : Role) (s : prepare.Prepare P) (H : Here G) (y : Bytes × Bytes)
    (z : core.result.Result wire.Landed Abort × prepare.Prepare P) : Prop :=
  z.2 = { s with early := z.2.early } ∧ (H.l.n ≠ 0 → z.2.early.ch.session = s.early.ch.session) ∧ (H.l.n ≠ 2 → z.2.early.audit = s.early.audit) ∧
  (∀ h w, role = .live → H.testAt X y.1 y.2 = .error (h, w) → ∃ a, z.1 = .Err a ∧ ∀ l : Line, Names a h (w.elim l fun v => { l with left := some (some v) })) ∧
  ∀ x o, Lands X role H y x → if H.SpentAt X x then z.1 = .Err .Spent else
    ∃ d, z.1 = .Ok d ∧ LandedIs role H.l d x y.1 ∧ EarlyIs X role z.2.early (nextAt X role H o x y.1)
theorem land_spec (h : Waiting' X role key s.early H) (hd : (show alloc.vec.Vec U8 from s.draw).val = []) (inc : Slice U8)
    (hf : role = .follower → ∃ x, Lands X role H (unframe (bytes inc.val)) x) :
    prepare.Prepare.land (X := X.ext) inst s inc ⦃ Landing' X role s H (unframe (bytes inc.val)) ⦄ := by
  have S := h.ch.group.sound
  have rd : s.early.ch.round.val = H.l.n + 1 := by have := h.ch.round; have := h.early.1; omega
  have dr : alloc.vec.Vec.is_empty Global s.draw = ok true := by simp [alloc.vec.Vec.is_empty, hd]
  obtain ⟨f0, -, -, -, fw, -⟩ := rounds_facts h.batch H.l.n h.bound
  rw [← h.fields] at f0 fw
  generalize ey : unframe (bytes inc.val) = y at hf ⊢
  let Q (z : core.result.Result wire.Landed Abort × channel.Channel) : Prop :=
    Takes X role H y (fun x => ChannelIs role (keysStand role H) 0 z.2 { H with l := H.linkAt X x y.1 }) z.1 ∧ (H.l.n ≠ 0 → z.2.session = s.early.ch.session)
  unfold prepare.Prepare.land
  split <;> refine spec_bind (Pₘ := Q) ?_ fun ⟨r, c⟩ ⟨q, qs⟩ => ?_
  · have n0 : H.l.n = 0 := by scalar_tac
    exact spec_mono (h.ch.open_spec h.flies h.waits ⟨n0, h.early.1⟩ (first_flies role S n0 h.early.2.1).2
      (fun v ns a _ b => session_spec X h.task.parts h.task.few v a b) inc) fun z q => ⟨ey ▸ q.1, fun c => absurd n0 c⟩
  rotate_left
  · exact spec_mono (h.ch.take_spec h.flies h.waits (by scalar_tac) inc) fun z q => ⟨ey ▸ q.1, fun _ => q.2.2.2.1⟩
  all_goals
    dsimp only at q qs
    have bad : ∀ a w, role = .live → H.testAt X y.1 y.2 = .error (a, w) → ∃ b, r = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) }) :=
      fun a w r e => by subst r; simpa only [Takes, e] using q
    cases r with
    | Err a =>
      simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, qs, fun _ => rfl, bad, fun x o l => by obtain ⟨d, e, -⟩ := Takes.lands q l; cases e⟩
    | Ok d =>
      have good : ∀ x, Lands X role H y x → LandedIs role H.l d x y.1 ∧ ChannelIs role (keysStand role H) 0 c { H with l := H.linkAt X x y.1 } :=
        fun x l => by obtain ⟨d', e, u⟩ := Takes.lands q l; cases e; exact u
      have no : ∀ a w, role = .live → H.testAt X y.1 y.2 = .error (a, w) → False := fun a w r e => by obtain ⟨b, e, -⟩ := bad a w r e; cases e
      obtain ⟨x₀, l₀⟩ : ∃ x, Lands X role H y x := by
        cases role with
        | follower => exact hf rfl
        | live => cases e : H.testAt X y.1 y.2 with
          | ok x => exact ⟨x, e⟩
          | error w => exact (no w.1 w.2 rfl e).elim
        | replay => cases e : H.l.cut y.1 y.2 with
          | some x => exact ⟨x, e⟩
          | none => simp [Takes, e] at q
      obtain ⟨g1, g2⟩ := good x₀ l₀
      have cr : c.round.val = H.l.n + 2 := by have := g2.round; have := h.early.1; simp only [Here.linkAt] at *; omega
      have ln : d.fields.val.length = H.l.fields.length := g1.count
      have := List.length_pos_of_ne_nil f0
      simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, secret_deref, dr, if_true]
      step as ⟨i1, hi1⟩
      have e1 : i1.val = H.l.fields.length - 1 := by rw [hi1]; simp [ln]
      obtain ⟨last, el, -⟩ := spec_imp_exists (g1.at_spec (n := i1) (by omega))
      have wd : H.l.n = 1 ∨ H.l.n = 2 → ∀ x, Lands X role H y x → bytes last.val = x.word ∧ x.word.length = 64 := fun c x l => by
        have := (good x l).1.word_spec (n := i1) (e1 ▸ fw c)
        rw [el, spec_ok] at this
        exact ⟨this.1, by rw [← this.1, bytes_length, this.2]⟩
      have later : H.l.n ≠ 0 → ∀ x o, Lands X role H y x → ChannelIs role true 0 c (nextAt X role H o x y.1) := fun n0 x o l => by
        have := (good x l).2
        rw [show keysStand role H = true by simp [keysStand, n0]] at this
        rw [nextAt, if_neg fun c => n0 c.2]; exact this.afterAt n0 o
      have ns : H.l.n ≠ 2 → ∀ x, ¬ H.SpentAt X x := fun c x sp => c sp.1
      rw [el, bind_tc_ok]
      split
      · have n0 : H.l.n = 0 := by scalar_tac
        refine spec_bind (Pₘ := fun c1 => ∀ x o, Lands X role H y x → ChannelIs role true 0 c1 (nextAt X role H o x y.1)) ?_ fun c1 hc1 =>
          (spec_ok _).2 ⟨rfl, fun c => absurd n0 c, fun _ => rfl, fun a w r e => (no a w r e).elim, fun x o l => ?_⟩
        · have one := fun x o l => derive_next h n0 (o := o) l (good x l).2
          obtain ⟨c1, e1, -⟩ := spec_imp_exists (one x₀ ⟨0, 0, 0⟩ l₀)
          rw [e1]
          exact (spec_ok _).2 fun x o l => by have := one x o l; rwa [e1, spec_ok] at this
        · rw [if_neg (ns (by omega) x)]
          exact ⟨d, rfl, (good x l).1, early_next h l.cut.choose_spec o rfl rfl rfl rfl (hc1 x o l) (by simp [n0]) (by simp [n0]) (by simp [n0])⟩
      have n0 : H.l.n ≠ 0 := by scalar_tac
      split
      · have n1 : H.l.n = 1 := by scalar_tac
        rw [to_vec_eq, bind_tc_ok]
        refine (spec_ok _).2 ⟨rfl, qs, fun _ => rfl, fun a w r e => (no a w r e).elim, fun x o l => ?_⟩
        rw [if_neg (ns (by omega) x)]
        exact ⟨d, rfl, (good x l).1, early_next h l.cut.choose_spec o rfl rfl rfl rfl (later n0 x o l) (by simp [n1])
          (by rw [if_pos n1]; exact wd (.inl n1) x l) (by simp [n1])⟩
      split
      · have n2 : H.l.n = 2 := by scalar_tac
        have tr : H.l.task.attempts ≠ 0 := by have := h.batch.attempts S; omega
        have au : ∀ x, Lands X role H y x → X.gOf "audit" [bytes c.session.val, bytes last.val] = H.auditAt X x := fun x l => by
          rw [(wd (.inr n2) x l).1, (good x l).2.session (by simp [Here.linkAt]), Here.auditAt, if_pos ⟨n2, tr⟩]; rfl
        refine spec_bind (Audit.draw_spec' X S h.task c.session last) fun o ho => ?_
        dsimp only at ho
        cases o with
        | none =>
          refine (spec_ok _).2 ⟨rfl, qs, fun _ => rfl, fun a w r e => (no a w r e).elim, fun x o l => ?_⟩
          rw [au x l] at ho
          rw [if_pos ⟨n2, tr, fun sv => by rw [if_pos sv] at ho; simp at ho⟩]
        | some a =>
          simp only [secret_deref, dr, bind_tc_ok, if_true]
          refine (spec_ok _).2 ⟨rfl, qs, fun c => absurd n2 c, fun a w r e => (no a w r e).elim, fun x o l => ?_⟩
          rw [au x l] at ho
          have sv : Served (H.auditAt X x) H.l.task.audits H.l.task.candidates 0 := by by_contra c; rw [if_neg c] at ho; cases ho
          rw [if_pos sv] at ho
          obtain ⟨a', ⟨⟩, ha⟩ := ho
          rw [if_neg fun sp => sp.2.2 sv]
          exact ⟨d, rfl, (good x l).1, early_next h l.cut.choose_spec o rfl rfl rfl rfl (later n0 x o l) (by simp [n2]) (by simp [n2])
            (by rw [if_pos n2]; exact ha _ rfl rfl)⟩
      · have n1 : H.l.n ≠ 1 := by scalar_tac
        have n2 : H.l.n ≠ 2 := by scalar_tac
        refine (spec_ok _).2 ⟨rfl, qs, fun _ => rfl, fun a w r e => (no a w r e).elim, fun x o l => ?_⟩
        rw [if_neg (ns n2 x)]
        exact ⟨d, rfl, (good x l).1, early_next h l.cut.choose_spec o rfl rfl rfl rfl (later n0 x o l) (by simp [n0]) (by simp [n1]) (by simp [n2])⟩
end Refine.Helped.Prep
