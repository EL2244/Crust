import Refine.MoulinHelped.Proof.Coordinator.LateTurn
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The rounds of a batch from the commit point on -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {i : Party G} {parts : List Bytes}
  {AtF : Batcher → Here G → Course G → Prop} {at' : ℕ → Party G} {s : Preparer} {ms : Messages} {w : Words G}

theorem turn_locked (S : Setting X key z t i parts AtF at') {k l h r H κ} (h0 : s.due.val = []) (hc : Chain X key z t i parts h k l r)
    (hb : Beside H l h) (hk : ∀ c x, k c x = .done κ) (hf : AtF s.follower H (.locked κ)) (hp : Past17 X key t parts s h)
    (hw : Hears t ms w) : coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ e =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w (noted e) (.early k l h r) ⦄ :=
  turn_locked' S h0 hc hb hk hf hp hw
theorem after_sub (t : MoulinHelped.Task G) : t.afterCommit.partyList ⊆ t.partyList := fun j hj => by
  rcases t with _ | ⟨S, _, _, _ | _, _⟩ | _ <;> first | exact hj | exact holders_olds _ hj
theorem after_signers (t : MoulinHelped.Task G) : t.afterCommit.signers = t.signers := by
  rcases t with _ | ⟨S, key, K, _ | k', w, T⟩ | _
  any_goals rfl
  ext j
  simp only [Task.afterCommit, Task.signers, Task.holders, Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
  refine ⟨fun u => ⟨u.1.elim (·.1) fun v => ?_, u.2⟩, fun u => ⟨.inl u, u.2⟩⟩
  exact (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take v))).1
/-- The round of the list, in which the follower ends with the batch and the coordinator adds the parts that it knows. -/
theorem turn_listed (S : Setting X key z t i parts AtF at') {m k l due pub H κ h} (hp : Past17 X key t parts s h)
    (hpub : pub = known t h κ ∧ Untold t κ) (hal : Alike l H.l) (hlong : l.fast = false)
    (hword : (H.reply (if t.slots = 0 then 4 else 7)).word = wordOf t h)
    (hf : AtF s.follower H (.listed κ)) (hdue : DueIs t.afterCommit [(false, t.groups 2816)] (bytes s.due.val) due) (hls : m.lists)
    (hsp : ¬ m.spread) (hec : m.echo ≠ ∅)
    (hk : ∀ l c x a, fit G.point t.afterCommit.parties t.f x = some a → (settled X l (k c x) {}).1 = .done (poolOf X t key (wordOf t h) κ a))
    (hw : Hears l.task ms w) : coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ e =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w (noted e) (.late m k l due pub) ⦄ := by
  obtain ⟨⟨skew, hch⟩, hwait, hfl, hst, -, htr, hlt, hln, hlf⟩ := S.follows.late s.follower H (.listed κ) hf (by simp)
  have lt : l.task = t.afterCommit := hal.t.symm.trans hlt
  have lf : l.fields = [.echo "loaded" t.afterCommit.partyList t.afterCommit.partyList [(false, t.groups 2816)]] := hal.fields.symm.trans hlf
  have lz : l.attempts = 0 := hal.attempts.symm.trans htr
  have ok : RoundOk l := hal.ok hfl.ok
  have en (j) : (Field.echo "loaded" t.afterCommit.partyList t.afterCommit.partyList [(false, t.groups 2816)]).entry l.task j = [(false, t.groups 2816)] := by simp [Field.entry]
  have one : Single l (.echo "loaded" t.afterCommit.partyList t.afterCommit.partyList [(false, t.groups 2816)]) [(false, t.groups 2816)] m :=
    ⟨lf, rfl, by rw [lt]; rfl, en, by simp, by have := groups_le t 2816; simp; omega, .inl hls, by simp [hsp, hec]⟩
  have bf : BFront s t.partyList l _ [(false, t.groups 2816)] m due H.l.picks :=
    ⟨ok, one, by rw [lt, ← hlt]; exact hch.group, hal.picked.fieldsAre rfl hwait.1.fields, by rw [lt]; exact set_after S hp.task,
      lt ▸ hdue, fun c => hst (by revert c; cases s.follower.stage <;> simp)⟩
  have home : l.task.committee = key.committee := lt ▸ key_home S
  have ended (s' : Preparer) (e1 : s'.task = s.task) (e2 : s'.digests = s.digests) (e3 : s'.replies = s.replies) :
      CoordinatorAt X key z t i parts AtF { s' with ended := true } .ended :=
    ⟨rfl, .inr ⟨e1 ▸ hp.task, by have := hp.digests; simp only [e2, e3, hp.replies, List.length_nil]; omega, by simp [e3, hp.replies]⟩⟩
  refine BFront.turn X bf hw ?_ ?_
  · intro y Y kept hy hY
    have fd : FindingsAre at' l.task y Y := hy at' (home ▸ S.committee)
    have e := ended (kept.elim s fun v => { s with due := v }) (by cases kept <;> rfl) (by cases kept <;> rfl) (by cases kept <;> rfl)
    unfold BatchRound noted
    dsimp only
    by_cases hF : (formal l w t.partyList).Nonempty
    · rw [if_pos hF] at hY ⊢; subst hY; exact ⟨y, rfl, fd, e⟩
    · rw [if_neg hF] at hY ⊢; rw [hY]; exact ⟨y, rfl, fd, e⟩
  intro hnf c₀ fields cuts kept a _ hfields hcuts hnames hfit _ _
  have kf : ∀ f' ∈ l.fields, routeOf f' ≠ .Word ∧ ∀ e, f' ≠ .packed e := by rw [lf]; simp [routeOf]
  have wf : WordFits l [] := fun f' a e => absurd e (kf f' a).1
  have pt := hcuts.parted
  obtain ⟨hx, lc, -⟩ := formed_cuts ok (short_session ok.sound lz (.inl bf.set.plain)) pt wf 0 l.party
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hx
  replace hx : l.cut (formedAll l (cutAll l w) [] 0).common ((formedAll l (cutAll l w) [] 0).own l.party) = some x := hx
  have by' (j) (hj : j ∈ l.task.partyList) := formed_bytes ok pt wf hx (n := 0) (by rw [lf]; rfl) rfl (j := j) (by rw [lt] at hj; exact hj)
  have fe := formedAll_eq (m := cutAll l w) one.caps [] 0
  rw [fe] at hx lc
  have nw := bf.set.plain
  have nt : l.task.attempts ≠ 0 := by
    rw [lt, show t.afterCommit.attempts = t.attempts by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl]
    obtain ⟨K, e⟩ := S.batch; have := S.sound.task; rw [e] at this ⊢; have := this.2.2.2.1; show K.attempts ≠ 0; omega
  obtain ⟨t1, -, t3, -, t5, -⟩ := took_alike (X := X) hal nw nt hx
  have ft : fit G.point t.afterCommit.parties t.f (tookAt X l (ByteBlame.formReply l (cutAll l w) [] 0)).2.1.list = some a := by
    rw [← t3, ← after_f, ← lt, ← hfit]
    refine fit_same fun j hj => ?_
    have hj := mem_olds.2 hj
    exact (list_eq ok hx (f := .echo "loaded" t.afterCommit.partyList t.afterCommit.partyList [(false, t.groups 2816)]) (l' := H.linkAt X x _) hal.t _ _ _ (by rw [lf]; simp) rfl (by rw [lt] at hj; exact hj)).trans (by rw [en, by' j hj])
  unfold restB
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (reply_spec (l := { l with picks := H.l.picks }) (m := cutAll l w) (word := []) (given := 0)
    (Near.ok (l' := l) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ok) (by rw [deref_val, hfields]; exact bf.fields) bf.group
    (by rw [deref_val]; exact hcuts) (fun ⟨f', a, e⟩ => absurd e (kf f' a).1) fun e a => absurd rfl ((kf _ a).2 e)) fun out ho => ?_
  replace ho : ReplyIs l.task out (ByteBlame.formReply l (cutAll l w) []) := fe ▸ ho
  refine spec_bind (shared_spec out (by rwa [← bytes_length, ho.1]) ok.sound.max) fun y hy => ?_
  refine spec_bind (S.follows.after rfl s.follower H (.listed κ) y.deref _ _ x hf (by rw [deref_val, hy, ho.1]) t1 a (t3 ▸ ft)) ?_
  rintro ⟨r2, p⟩ ⟨b, vv, H', keep, e1, haud, same, rd⟩
  dsimp only at e1 haud
  subst e1
  rw [hword] at rd
  have al := (t5 htr).same same htr
  have cnt : b.attempts.val.length = t.attempts := by
    rw [rd.count, al.t]; exact lt ▸ (by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl)
  simp only [uncurry_apply_pair]
  refine spec_bind (known_spec (s := { s with follower := p, due := kept }) S.sound
    ⟨⟨hp.rounded, hp.coordinator⟩, hp.task, hp.onKey, hp.replies, hp.digests, hp.rounds, haud ▸ hp.audit⟩ hpub.2
    (fun τ y e => by simp only [poolOf, Option.map_eq_some_iff] at e; obtain ⟨_, e, -⟩ := e; simp [e]) b.attempts cnt rd.attempts) fun v ⟨v1, v2⟩ => ?_
  refine (spec_ok _).2 ?_
  unfold BatchRound noted
  dsimp only
  rw [if_neg hnf, one.round X due w]
  dsimp only
  rw [if_neg (by simpa using fun j hj e he => not_not.1 fun c => hnames ⟨j, hj, e, he, c⟩), hfit]
  simp only [if_neg hec, hsp, Bool.false_eq_true, if_false, GoesLate, hk _ _ _ a ft]
  refine ⟨_, out, rfl, ho, ⟨⟨H', keep, ⟨⟨rd.ch, rd.task, rd.past, rd.keyed, rd.key, rd.table, rd.params, rd.difference, rd.gram, rd.s1⟩,
    v1.trans (cnt.symm.trans rd.count), rd.beyond, hpub.1 ▸ v2⟩, ⟨al.party, al.t, al.parts, al.n, al.start, al.attempts, al.rid, al.dg, al.nu, al.audited,
      al.fields.trans (session_fields rfl rfl lz lz)⟩, rfl, bf.set.home, bf.set.nodup, bf.set.ne⟩,
    home, congrArg (· + 1) (hal.n.symm.trans hln), lz, hlong, lt ▸ after_sub t, lt ▸ after_signers t⟩, ended { s with follower := p, due := kept } rfl rfl rfl⟩
theorem turn_late (S : Setting X key z t i parts AtF at') {m k l due pub} (h : CoordinatorAt X key z t i parts AtF s (.late m k l due pub))
    (hw : Hears l.task ms w) : coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ e =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w (noted e) (.late m k l due pub) ⦄ := by
  obtain ⟨e, H, κ, p, hp, hpub, hal, hs, hl, hn, hword, ⟨a, b, c, d⟩ | ⟨a, b, c, d, f, g⟩⟩ := h
  exacts [turn_spread S e hp hpub hal hs hl hn hword a b c d hw, turn_listed S hp hpub hal hl.2 hword a b c d f g hw]
end Refine.Helped.Coordinator
