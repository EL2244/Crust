import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Pace
import Refine.SeedEngineFirm.Proof.Honest.Gap.Linked
/-! # The parts of a step -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
open Refine.SeedEngineFirm.Honest.Gap (Cover)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y z : Member} {out reply : Bytes} {P : Plan}

theorem Pace.base (h : Pace aes k T H x) : Member.Reached aes x ∧ Live x ∧ T.Covers x.me x.mem := by
  induction h with
  | join x R n e =>
    exact ⟨R, ⟨(now_eq n nofun).1, (((reached_good R).2 (now_eq n nofun).1).1 (now_eq n nofun).2).2.1, .inl (now_eq n nofun).2⟩,
      e ▸ ⟨fun _ t => absurd rfl t, fun _ t => absurd rfl t, fun _ t => absurd rfl t⟩⟩
  | pass x y reply _ n e n' R c ih =>
    have := (Honest.Whole.join_take n e).1
    exact ⟨R, ⟨(now_eq n' nofun).1, this.1 ▸ ih.2.1.2.1, .inr (.inl (now_eq n' nofun).2)⟩, this.2.1 ▸ c⟩
  | send x y out _ n e R c ih =>
    obtain ⟨-, -, -, m, w, o, l, ls, t, rfl, -⟩ := Bridge.round_ok (reached_good ih.1) n ih.2.1.2.1
      (((reached_held ih.1).2 ih.2.1.1 ih.2.1.2.1).2.1 (now_eq n nofun).2).2.1 (Honest.Gap.round_of n e).2
    exact ⟨R, ⟨nofun, ih.2.1.2⟩, c⟩
  | take x reply a _ n e go _ R L c ih =>
    obtain ⟨-, -, -, g, o, t, p, f, l, more, -, q, -⟩ := Bridge.taken_ok (reached_good ih.1) n
      (((reached_held ih.1).2 ih.2.1.1 ih.2.1.2.1).2.1 (now_eq n nofun).2).2.1 e go
    exact ⟨R, L, by rw [q] at c ⊢; exact c⟩
  | form x _ s R c ih => exact ⟨R, ih.2.1, c⟩
  | gift x y _ g R c _ ih =>
    obtain ⟨m, e, -⟩ := Bridge.gift_grows (reached_good ih.1).1.1 g
    exact ⟨R, e ▸ ih.2.1, by cases g <;> exact c⟩
theorem Pace.good (h : Pace aes k T H x) : Good x := reached_good h.base.1
theorem Pace.firm (h : Pace aes k T H x) : FirmOk x.plan := h.good.1.1
theorem Pace.run (h : Pace aes k T H x) : x.plan.run = false := h.base.2.1.2.1
theorem Pace.track (h : Pace aes k T H x) (n : x.now = .Working) : Bridge.Track x :=
  ((reached_held h.base.1).2 h.base.2.1.1 h.run).2.1 (now_eq n nofun).2
/-- The pass of Join. -/
theorem pass_eq (n : x.now = .Joining) (e : x.take aes k reply = .ok (.ok (), y)) (n' : y.now = .Working) : x.On k ∧
    let m := Batch.drawn aes x.plan k .Mask x.rid (Batch.drawn aes x.plan k .Source x.rid x.mem)
    (x.plan.link.isSome → StartNeeds x.plan x.me m) ∧ ∃ v, let m := if x.plan.link.isSome then linkStart x.plan x.me m else m
      y = { x with mem := { m with handed := update m.handed (locks x.plan)[Honest.rank x]! v }
                   link := if x.plan.link.isSome then some (.start x.plan) else x.link, tally := none, phase := .Working, stage := .Ready } := by
  have fit := (Honest.Whole.take_now e).1
  unfold Member.take at e
  rw [if_pos ⟨fit, .inl n⟩, if_pos n] at e
  obtain ⟨a, e, q⟩ := halts_map.1 e
  obtain ⟨w1, -, w3⟩ := Honest.Whole.wrapped x.phase a
  rw [q] at w1 w3
  obtain rfl := w3 w1.symm
  unfold Member.joining at e
  split at e
  · rw [show y = (x.takeRoot reply).2 from congrArg (·.2) (halts_pure.1 e).symm, root_keeps] at n'
    cases n.symm.trans n'
  split at e
  swap
  · cases halts_pure.1 e
  obtain ⟨nd, e⟩ := need_bind.1 e
  cases halts_pure.1 e
  exact ⟨fit, nd, _, rfl⟩
/-- x forms, takes the step u of the link, stands prepared as z and sends out under the words ws. -/
structure Sends (aes : Cipher) (k : keys.Keys) (T : Table) (x : Member) (u : Party) (z y : Member) (out : Bytes) (ws : List Vec) : Prop where
  ready : x.stage = .Ready ∧ x.done < rounds x.plan ∧ x.sent.length = x.done + 1 ∧ x.views.length = x.done + 1 ∧ x.views[x.done]! = x.g
  pre : x.prepare = .ok (.ok (), z)
  link : x.toParty.form.linkStep = .ok (.ok (), u) ∧ z.link = u.link ∧ z.mem.points = u.mem.points ∧ z.mem.values = u.mem.values ∧
    z.mem.publics = u.mem.publics ∧ ∀ p j, (step x.plan p).kind = .Note j → z.mem.handed p = u.mem.handed p
  same : z.plan = x.plan ∧ z.done = x.done ∧ z.me = x.me ∧ z.setup = x.setup ∧ z.g = x.g ∧ z.crew = x.crew
  typed : ∃ s, Stands x.plan s z.mem
  cover : Cover T x.plan x.me z.mem
  cut : ∀ i < (loads x.plan (x.done + 1)).length, (loads x.plan (x.done + 1))[i]!.senders.testBit x.me →
    cutAt x.plan (x.done + 1) x.me i out = z.vector ws (loads x.plan (x.done + 1)) i
  owed : ∀ p ∈ places x.plan (x.done + 1), z.Owed p
  sums : ∀ p, (step x.plan p).kind = .Sum → z.mem.handed p = x.mem.handed p ∧ ((y.mem.handed p).There → y.mem.handed p = x.mem.handed p)
  after : ∃ hd st, let m := { z.mem with handed := hd, stars := st }; y.mem = m ∨
    y.mem = Batch.drawn aes x.plan k .Blind x.rid m
  shape : ∃ m w l ls t, y = { x with mem := m, waiting := w, link := z.link, stage := .Sent, works := l, lists := ls, tally := t, sent := x.sent ++ [out] }
theorem link_sums {a b : Party} (F : FirmOk a.plan) (e : a.linkStep = .ok (.ok (), b)) {p} (s : (step a.plan p).kind = .Sum) :
    b.mem.handed p = a.mem.handed p := by
  unfold Party.linkStep at e
  split at e
  · cases halts_pure.1 e; rfl
  split at e
  · next c =>
    obtain ⟨l, hl, -⟩ := c
    replace e := halts_pure.1 (need_bind.1 e).2
    unfold linkSums at e
    split at e <;> rename_i q <;> split at q <;> cases q <;> cases e
    refine Honest.Whole.fold_at _ (·.handed p) (fun d hd m => Honest.Whole.fold_at _ (·.handed p) (fun u hu m => update_of_ne (fun c => ?_) ..) m) _
    rw [c, (((link_ok F hl).dealers d (List.mem_of_mem_filter hd)).sums u hu).2.1.2.1] at s
    cases s
  split at e
  · obtain ⟨c, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    cases halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    exact Honest.Whole.fold_at (enterList a.plan _ _ _) (·.handed p) (fun _ _ _ => rfl) _
  split at e
  · cases halts_pure.1 (need_bind.1 e).2
    simp only [linkRows]
    cases (_ : Linked).coin <;> rfl
  · cases halts_pure.1 e; rfl
theorem prepare_sums (G : Good x) (n : x.now = .Working) (e : x.prepare = .ok (.ok (), z)) {p} (s : (step x.plan p).kind = .Sum) :
    z.mem.handed p = x.mem.handed p := by
  have W := (Honest.Whole.prepared G n e).after.works
  have hp := (Honest.Round.prepare_same e).1
  simp only [Member.prepare] at e
  obtain ⟨⟨o, b⟩, g, e⟩ := halts_bind.1 e
  split at e
  · rename_i c; exact absurd (Prod.mk.inj (halts_pure.1 e)).1 c
  obtain rfl : o = .ok () := not_not.1 ‹_›
  obtain ⟨v, e2, e⟩ := halts_bind.1 e
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨l, rfl⟩ : ∃ l, v = { x with toParty := b, works := l } :=
    Honest.Pair.loop_keeps (fun a => ∃ l, a = { x with toParty := b, works := l }) (fun _ _ _ e i =>
      Honest.Pair.loop_keeps (fun a => ∃ l, a = { x with toParty := b, works := l }) (fun _ _ b e ⟨_, i⟩ => ⟨b.works, by rw [weigh_keeps e, i]⟩) _ e i)
      _ e2 ⟨_, rfl⟩
  obtain ⟨hd, rfl, K⟩ := Honest.Rows.hands_run e3
  obtain ⟨u, a1, a3⟩ : ∃ u : Party, x.toParty.form.linkStep = .ok (.ok (), u) ∧ b.mem = u.mem := by
    simp only [Party.prepare, ite_bind] at g
    split at g
    · cases halts_pure.1 g
    split at g
    · cases halts_pure.1 g
    obtain ⟨⟨e1, u⟩, g1, g⟩ := halts_bind.1 g
    have s := Batch.Proof.Whole.link_stays g1
    split at g
    · rename_i c; cases halts_pure.1 g; exact absurd rfl c
    obtain rfl : e1 = .ok () := not_not.1 ‹_›
    split at g
    · cases halts_pure.1 g
    obtain ⟨w, g2, g⟩ := halts_bind.1 g
    have wu : w.mem = u.mem ∧ w.plan = u.plan := by
      split at g2
      · rcases Batch.Proof.Whole.weigh_parts g2 with ⟨-, e⟩ | ⟨t, i, a, -, -, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
      · rw [← halts_pure.1 g2]; exact ⟨rfl, rfl⟩
    rw [if_pos (show x.toParty.form.Prepares from G.1.2.1)] at g1
    rw [← (Prod.mk.inj (halts_pure.1 (need_bind.1 g).2)).2, show w.plan.folds.val = [] from (wu.2.trans s.1.plan) ▸ G.1.1.kind.2.2.2.1]
    exact ⟨u, g1, wu.1⟩
  refine ((K p).resolve_right ?_).trans (a3 ▸ (link_sums (a := x.toParty.form) G.1.1 a1 s).trans (congrFun (Honest.Pair.form_handed _) p))
  rintro ⟨u, hu, h⟩
  have R := ((W.has hu).1.test (hp ▸ G.1.1))
  replace hp : b.plan = x.plan := hp
  rw [← hp] at s
  rcases h with ⟨-, lt, rfl, -⟩ | ⟨a, ha, rfl, -⟩
  · exact nomatch s.symm.trans (R.levels _ ((Safe.test_facts R).2.1 ▸ lt)).1.1.2.1
  · exact nomatch s.symm.trans (R.lasts a ha).1.1.2.1
theorem sends (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k) (h : Pace aes k T H x) (n : x.now = .Working)
    (e : x.send aes k = .ok (.ok out, y)) (c : T.Covers x.me y.mem) : ∃ u z ws, Sends aes k T x u z y out ws := by
  have G := h.good
  obtain ⟨fit, r⟩ := Honest.Gap.round_of n e
  obtain ⟨lv, ty, s, st, ls, -⟩ := h.track n
  obtain ⟨rd, hd, -, m, w, o, l, li, t, ey, -⟩ := Bridge.round_ok G n h.run ty r
  obtain rfl : s = x.done := st.elim (·.2) fun c => nomatch rd.symm.trans c.1
  obtain ⟨-, z, v, t', body, rest, e1, e2, e3, eo, ey'⟩ := Bridge.round_parts G n h.run r
  obtain ⟨u, hu⟩ := Honest.Gap.prepare_link G n e1
  obtain ⟨fo, ⟨_, R⟩, -⟩ := safeFirm_holds W X aes A al x h.base.1
  obtain ⟨⟨_, R1⟩, -⟩ := Honest.Gap.vector_length W A al K h.base.1 n e1 e
  obtain ⟨a1, a5, a2, a3, a4, a6, -⟩ := Honest.Round.prepare_same e1
  have en := word_val (n := x.done + 1) (by have := fo.kind.2.2.2.2.2; omega)
  obtain ⟨d, -, Hw⟩ := WP.spec_imp_exists (words_spec below W A fo R K fit (Build.word (x.done + 1)) (by omega) (by omega) (worded_pos W fo (by omega)))
  rw [en] at Hw
  replace Hw : HoldWords x.plan (x.done + 1) d.val (x.words aes k (x.done + 1)) := fun i hi =>
    have li : i < d.val.length := by rw [Hw.1, asks, List.length_append]; omega
    ⟨li, by simpa [getElem!_pos d.val i li] using Hw.2.2.1 i hi⟩
  generalize x.words aes k (x.done + 1) = ws at Hw e2 e3
  obtain ⟨-, -, cut⟩ := Honest.Pair.vectors_are W below (a1 ▸ fo) R1 (a1 ▸ a5 ▸ hd) (a1 ▸ a5 ▸ Hw) e2 rest
  rw [a1, a2, a5, ← eo] at cut
  obtain ⟨ow, -⟩ := Honest.Rows.vectors_run e2
  rw [a1, a5] at ow
  obtain ⟨-, z', p', q⟩ := Honest.Whole.sent_is G n e
  obtain rfl : z = z' := (Prod.mk.inj (Except.ok.inj (e1.symm.trans p'))).2
  have aft := Honest.Gap.sent_mem G n h.run e1 e
  refine ⟨u, z, ws, ⟨rd, hd, ls, lv, R.logs.2.2.1⟩, e1, hu, ⟨a1, a5, a2, a3, a4, a6⟩, ⟨_, a1 ▸ R1.store⟩, Honest.Gap.cover_before G n e1 e c,
    fun i hi s => (cut i hi s).1, fun p hp => (ow p hp).1, fun p s => ⟨prepare_sums G n e1 s, ?_⟩, aft, m, w, l, li, t, by rw [← q.same.2.1, ey]⟩
  obtain ⟨-, -, li, st, ev⟩ := Honest.Rows.vectors_run e2
  have : y.mem.handed = v.mem.handed := by
    rw [ey']
    show t'.mem.handed = _
    unfold Member.tail at e3
    obtain ⟨⟨s, a⟩, e1, e⟩ := halts_bind.1 e3
    have : a.mem.handed = v.mem.handed := by
      cases q : commitIn v.plan (x.done + 1) <;> rw [q] at e1
      · cases halts_pure.1 e1; rfl
      · obtain ⟨⟨s, z⟩, e2, e1⟩ := halts_bind.1 e1
        cases halts_pure.1 e1
        obtain rfl := (Honest.Whole.sums_is e2).1
        simp only [Member.commit, Honest.Whole.blinded]
        split <;> rfl
    replace e := congrArg (·.2) (halts_pure.1 e)
    dsimp only at e
    rw [← e]
    split
    · obtain ⟨t', e'⟩ := Safe.reveal_keeps a
      dsimp only; rw [e']; exact this
    · exact this
  rw [this, ev, ← prepare_sums G n e1 s]
  dsimp only
  split
  exacts [fun t => absurd rfl t, fun _ => rfl]
/-- An own list has its vector. -/
theorem list_load (F : FirmOk P) {r p j : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hp : p ∈ places P r) (l : IsList (step P p)) (s : Batch.Sends (step P p) j) :
    ∃ i < (loads P r).length, (loads P r)[i]!.carry = .list p ∧ (loads P r)[i]!.senders.testBit j ∧ (loads P r)[i]!.ring = (step P p).ring := by
  obtain ⟨a, q⟩ := l
  have un : p ∈ Message.unpacked P r := List.mem_filter.2 ⟨hp, decide_eq_true (Relay.unpacked_of_kind F.toFramed ((F.mem_places h1 h2).1 hp).1
    (fun c => by rcases q with q | q <;> exact nomatch q.symm.trans c) fun c => by rcases q with q | q <;> exact nomatch q.symm.trans c)⟩
  obtain ⟨l, hl, c⟩ := List.mem_flatMap.1 (Message.ones P r ▸ un)
  obtain ⟨-, w, ew⟩ := Message.of_one hl c
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hl
  rw [← getElem!_pos (loads P r) i hi] at ei
  exact ⟨i, hi, by rw [ei, ew]; exact (Message.single_list ⟨a, q⟩).1, by rw [ei, ew, Message.single_fields.2]; exact s, by rw [ei, ew, Message.single_fields.1]⟩

end Refine.SeedEngineFirm.Dispute.Owner.Wires
