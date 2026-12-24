import Refine.MoulinHelped.Proof.Coordinator.Known
import Refine.MoulinHelped.Proof.Coordinator.LateModel
import Refine.MoulinHelped.Proof.Coordinator.LatePath
import Refine.MoulinHelped.Proof.Coordinator.Took
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The rounds of a batch past the commit point: the spread and the list -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {i : Party G} {parts : List Bytes}
  {AtF : Batcher → Here G → Course G → Prop} {at' : ℕ → Party G} {s : Preparer} {ms : Messages} {w : Words G}

theorem answer_matrix (l : Link G) (rho) : answer X l (.matrix rho) = X.ora (.a rho) := by
  rw [answer_eq]; rfl
theorem after_home' (t : MoulinHelped.Task G) : t.afterCommit.committee = t.committee := by rcases t with _ | ⟨S, key, K, _ | _, w⟩ | _ <;> rfl
theorem after_new' (t : MoulinHelped.Task G) : t.afterCommit.receivers = t.receivers := by rcases t with _ | ⟨S, key, K, _ | _, w⟩ | _ <;> rfl
theorem after_f (t : MoulinHelped.Task G) : t.afterCommit.f = t.f := by unfold Task.f; rw [after_home']
theorem after_groups (t : MoulinHelped.Task G) (n : ℕ) : t.afterCommit.groups n = t.groups n := by unfold Task.groups; rw [after_f]
theorem after_rounded (t : MoulinHelped.Task G) : rounded t.afterCommit = rounded t := by
  funext x d; unfold rounded; rw [show t.afterCommit.row = t.row by unfold Task.row; rw [after_home']]
theorem symbols_short (t : MoulinHelped.Task G) (n : ℕ) (v : Vals) (e : ℕ) :
    codeword t.f (cut (n, 0) v) e = cut (t.groups n, 0) (codeword t.f (cut (n, 0) v) e) := by
  have := (groups_bounds t n).2
  funext g
  refine Prod.ext ?_ ?_
  · simp only [cut]; split
    · rfl
    · simp only [codeword, curve_at, Prod.fst_sum, Prod.fst_mul, cut]
      exact Finset.sum_eq_zero fun e _ => by rw [if_neg (by nlinarith), mul_zero]
  · simp [codeword, curve_at, cut, Prod.snd_sum]
theorem key_home (S : Setting X key z t i parts AtF at') : t.afterCommit.committee = key.committee := by
  obtain ⟨K, e⟩ := S.batch; rw [after_home', e]; rfl
theorem set_after (S : Setting X key z t i parts AtF at') (ht : BatchTaskIs s.task t parts) :
    SetIs (alloc.vec.Vec.deref s.task.group.old) t.afterCommit t.partyList :=
  have sd := S.sound
  ⟨by rw [deref_val]; exact ht.group.old, fun _ a => by rw [after_home']; exact sd.task.1 (mem_olds.1 a), good_olds.1,
    fun e => by have := sd.olds_pos.1; rw [e] at this; simp at this, by rw [after_new']; exact batch_new ⟨sd.task, by obtain ⟨K, e⟩ := S.batch; rw [e]⟩⟩
theorem reply_cons {H H' : Here G} {c : Broadcast G} (e : H'.past = c :: H.past) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ H.past.length) :
    H'.reply n = H.reply n := by
  unfold Here.reply
  rw [e, List.reverse_cons]
  rcases n with _ | n
  · omega
  · simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using hn)]
/-- The round of the spread: the coordinator tests the points, replies, and its follower lists. -/
theorem turn_spread (S : Setting X key z t i parts AtF at') {m k l due pub} (hend : s.ended = false) {H κ h}
    (hp : Past17 X key t parts s h) (hpub : pub = known t h κ ∧ Untold t κ) (hal : Alike l H.l) (hseat : l.party = i) (hlive : l.live = 0 ∧ l.fast = false)
    (hlen : (if t.slots = 0 then 4 else 7) ≤ H.past.length) (hword : (H.reply (if t.slots = 0 then 4 else 7)).word = wordOf t h)
    (hf : AtF s.follower H (.spread κ)) (hdue : due = none) (h0 : s.due.val = [])
    (hk : PartySteps.send m k = openMaskedKey t.afterCommit i key (wordOf t h) κ.revealed) (hw : Hears l.task ms w) :
    coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ e =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w (noted e) (.late m k l due pub) ⦄ := by
  subst hdue
  obtain ⟨⟨skew, hch⟩, hwait, hfl, hst, hstart, htr, hlt, hln, hlf⟩ := S.follows.late s.follower H (.spread κ) hf (by simp)
  have lt : l.task = t.afterCommit := hal.t.symm.trans hlt
  have lf : l.fields = [.batched "load" (false, 2816)] := hal.fields.symm.trans hlf
  have lz : l.attempts = 0 := hal.attempts.symm.trans htr
  have keep := S.holds
  have ao : t.afterCommit.parties = t.holders := by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
  have ane : t.afterCommit.parties ≠ ∅ := fun c => by rw [ao] at c; rw [c] at keep; cases keep
  obtain ⟨m₀, k₀, he, hsp, hls, hec, hk₀⟩ := loading_shape t.afterCommit i key (wordOf t h) κ.revealed
  rw [he] at hk
  injection hk with em ek
  subst em ek
  have ok : RoundOk l := hal.ok hfl.ok
  have one : Single l (.batched "load" (false, 2816)) [(false, 2816)] m :=
    ⟨lf, rfl, rfl, fun _ => rfl, by simp, by simp, .inl hls, by simp [hsp]⟩
  have bf : BFront s t.partyList l (.batched "load" (false, 2816)) [(false, 2816)] m none H.l.picks :=
    ⟨ok, one, by rw [lt, ← hlt]; exact hch.group, hal.picked.fieldsAre rfl hwait.1.fields, by rw [lt]; exact set_after S hp.task,
      by simp [DueIs, h0], fun c => hst (by revert c; cases s.follower.stage <;> simp)⟩
  have home : l.task.committee = key.committee := lt ▸ key_home S
  refine BFront.turn X bf (by rwa [lt] at hw ⊢) ?_ ?_
  · intro y Y kept hy hY
    have fd : FindingsAre at' l.task y Y := hy at' (home ▸ S.committee)
    have ended : CoordinatorAt X key z t i parts AtF { kept.elim s (fun v => { s with due := v }) with ended := true } .ended := by
      refine ⟨rfl, .inr ⟨?_, ?_, ?_⟩⟩ <;> cases kept <;> simp [hp.task, hp.replies] <;> have := hp.digests <;> omega
    unfold BatchRound noted
    dsimp only
    by_cases hF : (formal l w t.partyList).Nonempty
    · rw [if_pos hF] at hY ⊢; subst hY; exact ⟨y, rfl, fd, ended⟩
    · rw [if_neg hF] at hY ⊢; rw [hY]; exact ⟨y, rfl, fd, ended⟩
  · intro hnf c₀ fields cuts kept a hc₀ hfields hcuts hnames hfit hcut hkept
    have kf : ∀ f' ∈ l.fields, routeOf f' ≠ .Word ∧ ∀ e, f' ≠ .packed e := by rw [lf]; simp [routeOf]
    have wf : WordFits l [] := fun f' a e => absurd e (kf f' a).1
    have pt : ∀ j ∈ partyList l.task, Parted l j (cutAll l w j) := fun j hj => (hcuts.at hj).2.1
    have sh : Short l := short_session ok.sound lz (.inl bf.set.plain)
    obtain ⟨hx, lc, -⟩ := formed_cuts ok sh pt wf 0 l.party
    have fe := formedAll_eq (m := cutAll l w) one.caps [] 0
    rw [fe] at hx lc
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hx
    replace hx : l.cut (ByteBlame.formReply l (cutAll l w) []).common ((ByteBlame.formReply l (cutAll l w) []).own l.party) = some x := hx
    have hxH : H.l.cut (ByteBlame.formReply l (cutAll l w) []).common ((ByteBlame.formReply l (cutAll l w) []).own l.party) = some x := by
      rw [cut_congr hal.t hal.party hal.fields]; exact hx
    unfold restB
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (reply_spec (l := { l with picks := H.l.picks }) (m := cutAll l w) (word := []) (given := 0)
      (Near.ok (l' := l) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ok) (by rw [deref_val, hfields]; exact bf.fields) bf.group
      (by rw [deref_val]; exact hcuts) (fun ⟨f', a, e⟩ => absurd e (kf f' a).1) fun e a => absurd rfl ((kf _ a).2 e)) fun out ho => ?_
    replace ho : ReplyIs l.task out (ByteBlame.formReply l (cutAll l w) []) := fe ▸ ho
    refine spec_bind (shared_spec out (by rwa [← bytes_length, ho.1]) ok.sound.max) fun y hy => ?_
    refine spec_bind (S.follows.after rfl s.follower H (.spread κ) (alloc.vec.Vec.deref y) _ _ x hf (by rw [deref_val, hy, ho.1]) hxH) ?_
    rintro ⟨r2, p⟩ ⟨⟨vv, hvv⟩, haud, H', hf', hsame, hpast⟩
    dsimp only at hvv haud
    subst hvv
    obtain ⟨-, -, -, hst', -⟩ := S.follows.late p H' (.listed κ) hf' (by simp)
    have ne : prepare.Prepare.is_early (either X) p = Result.ok false := by
      unfold prepare.Prepare.is_early; split <;> simp_all
    simp only [uncurry_apply_pair, ne, bind_tc_ok, Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ?_
    -- the model's round
    set v := ByteBlame.formReply l (cutAll l w) []
    set y' := tookAt X l v
    have lr : lateRound X l m none (cutAll l w) = .reply v { y'.1 with taken := (List.range l.live).countP fun n => (a 0 n).1 = 1 } y'.2.1
        (fun j => codeword l.task.f (MoulinHelped.unpack [(false, 2816)] (entryOf (cutAll l w j) 0)) (G.point l.party)) (a 0) (some (a 0)) := by
      rw [one.round X none w]
      dsimp only
      rw [if_neg (by simp), hfit]
      dsimp only
      simp only [hls, hec, hsp, true_or, ↓reduceIte, ane]
      rfl
    have own := fit_symbols (u := fun j => MoulinHelped.unpack [(false, 2816)] (entryOf (cutAll l w j) 0)) hfit (G.point l.party)
    obtain ⟨own, eo⟩ := Option.isSome_iff_exists.1 own
    obtain ⟨m', k', ek, el, es, ee, ed⟩ := hk₀ y'.2.1 _ own (by rw [← lt]; exact eo)
    unfold BatchRound noted
    dsimp only
    rw [if_neg hnf, lr]
    show match (settled X _ (k y'.2.1 _) {}).1 with | .send s k => _ | .done pool => _ | _ => False
    rw [ek]
    refine ⟨out, rfl, ho, rfl, H', κ, h, ?_, hpub, ?_, by rw [← hseat]; rfl, hlive, by rw [hpast]; simp; omega,
      by rw [reply_cons hpast (by split <;> omega) hlen]; exact hword, .inr ⟨hf', ?_, ?_, by simp [es], ?_, ?_⟩⟩
    · exact ⟨⟨hp.rounded, hp.coordinator⟩, hp.task, hp.onKey, rfl, hp.digests, hp.rounds, haud ▸ hp.audit⟩
    · have nw : l.task.receivers = ∅ := by rw [lt, after_new']; exact batch_new ⟨S.sound.task, by obtain ⟨K, e⟩ := S.batch; rw [e]⟩
      have nt : l.task.attempts ≠ 0 := by
        rw [lt, show t.afterCommit.attempts = t.attempts by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl]
        obtain ⟨K, e⟩ := S.batch; have := S.sound.task; rw [e] at this ⊢; have := this.2.2.2.1; show K.attempts ≠ 0; omega
      have ta := (took_alike (X := X) hal nw nt hx).2.2.2.2.1 htr
      have a2 := ta.same hsame htr
      exact ⟨a2.party, a2.t, a2.parts, a2.n, a2.start, a2.attempts, a2.rid, a2.dg, a2.nu, a2.audited,
        a2.fields.trans (session_fields (l' := (tookAt X l v).1) rfl rfl lz lz)⟩
    · refine ⟨_, rfl, ?_, ?_, fun e => ?_⟩
      · simp only [Task.groups, Check.ceilDiv]; exact (Nat.div_pos (by omega) (by omega)).ne'
      · rw [hkept]; simp only [keptOf]; rw [lt, after_groups]
      · have c0 : cut (2816, 0) (a 0) = a 0 := by simpa [Form.span, span] using hcut
        rw [after_f, ← c0, show span (false, t.groups 2816) = (t.groups 2816, 0) from rfl, ← after_groups t, ← after_f t]
        exact (symbols_short t.afterCommit 2816 (a 0) e).symm
    · rw [el, ao]; exact decide_eq_true keep
    · rw [ee]; exact ane
    · intro _ c' x' a' ha'
      rw [ed c' x' a' (by rw [after_f]; exact ha')]
      simp only [settled, answer_matrix, poolOf, after_f, after_rounded]

/-! ## The round of the lock -/
theorem earlyRound_link {key : KeyInfo} {l : Link G} {h : ByteBlame.RoundLog G} {r zz m v l' h' r' a} (e : earlyRound X key l h r zz m = .reply v l' h' r' a) :
    l'.party = l.party ∧ (l'.live = l.live ∧ l'.fast = l.fast) ∧ l'.task = l.task ∧ l' = (tookAt X l v).1 ∧ h' = h ++ [(l, m, v, (tookAt X l v).2.1)] ∧ r' = (tookAt X l v).2.1 := by
  rw [earlyRound_eq] at e
  unfold roundOn at e
  dsimp only at e
  split_ifs at e <;> injection e with e1 e2 e3 e4 <;> subst e1 e2 e3 e4 <;> exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem Chain.party {h k l r} (c : Chain X key z t i parts h k l r) : l.party = i ∧ (l.live = 0 ∧ l.fast = false) ∧ l.task = t := by
  induction c with
  | start => exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
  | next _ _ e _ _ ih => obtain ⟨a, b, d, -⟩ := earlyRound_link e; exact ⟨a.trans ih.1, ⟨b.1.trans ih.2.1.1, b.2.trans ih.2.1.2⟩, d.trans ih.2.2⟩
theorem typed_append {t : MoulinHelped.Task G} {h : ByteBlame.RoundLog G} (y) {n : ℕ} (hn : n < h.length) :
    (typed t (h ++ [y])).rounds[n]? = (typed t h).rounds[n]? := by
  simp only [typed, List.map_append]
  rw [List.getElem?_append_left (by simpa using hn)]
theorem known_append {t : MoulinHelped.Task G} {h : ByteBlame.RoundLog G} (y) (κ : PrepResult G) (hn : 6 ≤ h.length) : known t (h ++ [y]) κ = known t h κ := by
  have e1 := typed_append (t := t) y (show 1 < h.length by omega)
  have e2 := typed_append (t := t) y (show 2 < h.length by omega)
  have e5 := typed_append (t := t) y (show 5 < h.length by omega)
  funext τ
  simp only [known, RoundLog.roundingSum, RoundLog.read, e1, e2, e5]
theorem wordOf_append {t : MoulinHelped.Task G} {h : ByteBlame.RoundLog G} (y) (hn : 7 ≤ h.length) :
    (h ++ [y])[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word) = wordOf t h := by
  unfold wordOf; rw [List.getElem?_append_left (by split <;> omega)]
theorem set_at (S : Setting X key z t i parts AtF at') (ht : BatchTaskIs s.task t parts) : SetIs (alloc.vec.Vec.deref s.task.group.old) t t.partyList :=
  have sd := S.sound
  ⟨by rw [deref_val]; exact ht.group.old, fun _ a => sd.task.1 (mem_olds.1 a), good_olds.1,
    fun e => by have := sd.olds_pos.1; rw [e] at this; simp at this, batch_new ⟨sd.task, by obtain ⟨K, e⟩ := S.batch; rw [e]⟩⟩
theorem reply_of {H : Here G} {h : ByteBlame.RoundLog G} (e : H.past = (h.map (·.2.2.2)).reverse) {n : ℕ} (h1 : 1 ≤ n) :
    (H.reply n).word = h[n - 1]?.elim 0 (·.2.2.2.word) := by
  unfold Here.reply; rw [e, List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h[n - 1]? <;> rfl
theorem Alike.narrow {a b : Link G} (h : Alike a b) (h0 : a.attempts = 0) :
    Alike (if a.task.slots = 0 then a else { a with task := a.task.afterCommit, n := 17 }) (narrowed b) := by
  unfold narrowed
  rw [h.t]
  split
  · exact h
  · exact ⟨h.party, rfl, h.parts, rfl, h.start, h.attempts, h.rid, h.dg, h.nu, h.audited,
      session_fields rfl rfl h0 (h.attempts.trans h0)⟩
/-- The round that locks: the coordinator replies, and its follower spreads past the commit point. -/
theorem turn_locked' (S : Setting X key z t i parts AtF at') {k l h r H κ} (h0 : s.due.val = []) (hc : Chain X key z t i parts h k l r)
    (hb : Beside H l h) (hk : ∀ c x, k c x = .done κ) (hf : AtF s.follower H (.locked κ)) (hp : Past17 X key t parts s h)
    (hw : Hears t ms w) : coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ e =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w (noted e) (.early k l h r) ⦄ := by
  obtain ⟨⟨skew, hch⟩, hwait, hfl, hst, hstart, htr, hlt, hln, hlf⟩ := S.follows.late s.follower H (.locked κ) hf (by simp)
  have hal := hb.link
  obtain ⟨hseat, hlive, lt⟩ := hc.party
  have lf : l.fields = [.echo "locked" t.partyList (t.holders.sort (· ≤ ·))] := hal.fields.symm.trans hlf
  have lz : l.attempts = 0 := hal.attempts.symm.trans htr
  have ln : l.n = (if t.slots = 0 then 16 else 17) := hal.n.symm.trans hln
  have hr16 : 16 ≤ h.length := hp.rounds
  have ok : RoundOk l := hal.ok hfl.ok
  have one_ne : t.parties ≠ ∅ := fun c => by have := S.sound.olds_pos.1; rw [Task.partyList, c] at this; simp at this
  set c0 : Outgoing G OutputShares := { echo := t.parties }
  have one : Single l (.echo "locked" t.partyList (t.holders.sort (· ≤ ·))) [] c0 :=
    ⟨lf, rfl, by rw [lt]; rfl, fun j => by simp [valueForm, Field.entry], by simp, by simp, .inr (.inr rfl), by simp [c0, one_ne]⟩
  have bf : BFront s t.partyList l (.echo "locked" t.partyList (t.holders.sort (· ≤ ·))) [] c0 none H.l.picks :=
    ⟨ok, one, by rw [lt, ← hlt]; exact hch.group, hal.picked.fieldsAre rfl hwait.1.fields, by rw [lt]; exact set_at S hp.task,
      by simp [DueIs, h0], fun c => hst (by revert c; cases s.follower.stage <;> simp)⟩
  have home : l.task.committee = key.committee := by rw [lt]; obtain ⟨K, e⟩ := S.batch; rw [e]; rfl
  refine BFront.turn X bf (by rwa [lt]) ?_ ?_
  · intro y Y kept hy hY
    have fd : FindingsAre at' l.task y Y := hy at' (home ▸ S.committee)
    have ended : CoordinatorAt X key z t i parts AtF { kept.elim s (fun v => { s with due := v }) with ended := true } .ended := by
      refine ⟨rfl, .inr ⟨?_, ?_, ?_⟩⟩ <;> cases kept <;> simp [hp.task, hp.replies] <;> have := hp.digests <;> omega
    unfold BatchRound noted
    dsimp only
    have ef : formal l w l.task.partyList = formal l w t.partyList := by rw [lt]
    rw [ef]
    by_cases hF : (formal l w t.partyList).Nonempty
    · rw [if_pos hF] at hY ⊢; subst hY; exact ⟨y, rfl, fd, ended⟩
    · exfalso
      rw [if_neg hF, one.round X none w] at hY
      dsimp only at hY
      rw [if_neg (by simp)] at hY
      obtain ⟨a, ea⟩ := fit_of_curve (x := G.point) (s := l.task.parties) (f := l.task.f) (l := fun j => MoulinHelped.unpack [] (entryOf (cutAll l w j) 0)) (c := 0)
        fun j _ => by simp [curve]; rfl
      rw [ea] at hY
      dsimp only at hY
      split_ifs at hY <;> cases hY
  · intro hnf c₀ fields cuts kept a hc₀ hfields hcuts hnames hfit hcut hkept
    have kf : ∀ f' ∈ l.fields, routeOf f' ≠ .Word ∧ (∀ n, f' ≠ .image n ∧ f' ≠ .clear n) ∧ ∀ e, f' ≠ .packed e := by
      rw [lf]; simp [routeOf]
    have wf : WordFits l [] := fun f' a e => absurd e (kf f' a).1
    have pt : ∀ j ∈ partyList l.task, Parted l j (cutAll l w j) := fun j hj => (hcuts.at hj).2.1
    have sh : Short l := short_session ok.sound lz (.inl bf.set.plain)
    obtain ⟨hx, lc, -⟩ := formed_cuts ok sh pt wf 0 l.party
    have fe := formedAll_eq (m := cutAll l w) one.caps [] 0
    rw [fe] at hx lc
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hx
    replace hx : l.cut (ByteBlame.formReply l (cutAll l w) []).common ((ByteBlame.formReply l (cutAll l w) []).own l.party) = some x := hx
    have hxH : H.l.cut (ByteBlame.formReply l (cutAll l w) []).common ((ByteBlame.formReply l (cutAll l w) []).own l.party) = some x := by
      rw [cut_congr hal.t hal.party hal.fields]; exact hx
    unfold restB
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (reply_spec (l := { l with picks := H.l.picks }) (m := cutAll l w) (word := []) (given := 0)
      (Near.ok (l' := l) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ok) (by rw [deref_val, hfields]; exact bf.fields) bf.group
      (by rw [deref_val]; exact hcuts) (fun ⟨f', a, e⟩ => absurd e (kf f' a).1) fun e a => absurd rfl ((kf _ a).2.2 e)) fun out ho => ?_
    replace ho : ReplyIs l.task out (ByteBlame.formReply l (cutAll l w) []) := fe ▸ ho
    refine spec_bind (shared_spec out (by rwa [← bytes_length, ho.1]) ok.sound.max) fun y hy => ?_
    refine spec_bind (S.follows.after rfl s.follower H (.locked κ) (alloc.vec.Vec.deref y) _ _ x hf (by rw [deref_val, hy, ho.1]) hxH) ?_
    rintro ⟨r2, p⟩ ⟨⟨vv, hvv⟩, haud, H', hf', hsame, hpast⟩
    dsimp only at hvv haud
    subst hvv
    obtain ⟨-, -, -, hst', -⟩ := S.follows.late p H' (.spread κ) hf' (by simp)
    have ne : prepare.Prepare.is_early (either X) p = Result.ok false := by
      unfold prepare.Prepare.is_early; split <;> simp_all
    simp only [uncurry_apply_pair, ne, bind_tc_ok, Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ?_
    set v := ByteBlame.formReply l (cutAll l w) []
    set y' := tookAt X l v
    have er : earlyRound X key l h r (z l.n) (cutAll l w) = .reply v y'.1 (h ++ [(l, cutAll l w, v, y'.2.1)]) y'.2.1
        (X.gOf "audit" [y'.1.sid, y'.2.2.word]) := by
      rw [earlyRound_eq]
      unfold roundOn viewOn
      rw [formed_free kf]
      dsimp only
      rw [if_neg (by rw [ln]; split <;> omega), if_neg (by rw [ln]; split <;> omega), if_neg (by rw [ln]; split <;> omega)]
    obtain ⟨m₁, k₁, he, hsp, hls, hec, -⟩ := loading_shape l.task.afterCommit l.party key
      ((h ++ [(l, cutAll l w, v, y'.2.1)])[if l.task.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed
    unfold BatchRound noted
    dsimp only
    rw [show formal l w l.task.partyList = formal l w t.partyList by rw [lt], if_neg hnf, er]
    dsimp only
    rw [if_neg (by rw [ln]; split <;> omega), hk]
    dsimp only
    unfold GoesLate
    rw [he]
    dsimp only [settled]
    have nw : l.task.receivers = ∅ := by rw [lt]; exact batch_new ⟨S.sound.task, by obtain ⟨K, e⟩ := S.batch; rw [e]⟩
    have nt : l.task.attempts ≠ 0 := by
      rw [lt]; obtain ⟨K, e⟩ := S.batch; have := S.sound.task; rw [e] at this ⊢; have := this.2.2.2.1; show K.attempts ≠ 0; omega
    have ta := (took_alike (X := X) hal nw nt hx).2.2.2.2.1 htr
    refine ⟨out, rfl, ho, rfl, H', κ, h, ⟨⟨hp.rounded, hp.coordinator⟩, hp.task, hp.onKey, rfl, hp.digests, hp.rounds, haud ▸ hp.audit⟩,
      ⟨by rw [lt, known_append _ _ (by omega)], fun k0 => packed_told k0 hc hk k0⟩, ?_, ?_, ?_, ?_, ?_, .inl ⟨hf', rfl, ?_, ?_⟩⟩
    · have a1 := ta.narrow lz
      refine a1.same hsame ?_
      unfold narrowed; split <;> exact htr
    · split <;> exact hseat
    · split <;> exact hlive
    · rw [hpast, hb.past]; simp; split <;> omega
    · rw [reply_cons hpast (by split <;> omega) (by rw [hb.past]; simp; split <;> omega), reply_of hb.past (by split <;> omega)]
      unfold wordOf; split <;> rfl
    · show kept.val = []
      have e := hkept; simp only [keptOf] at e
      simpa [bytes] using e
    · rw [he.symm, lt, hseat, wordOf_append _ (by omega)]
end Refine.Helped.Coordinator
