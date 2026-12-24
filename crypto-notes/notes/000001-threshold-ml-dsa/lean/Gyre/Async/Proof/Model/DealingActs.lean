import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Proof.Model.OutputRead

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem shareFor_ok {s : Sid P A} {j : ℕ} {sh : Share A} (h : c.shareFor Faults.none x s j = some sh) :
    ShareOk c s j sh := by
  intro k hk
  unfold Ctx.shareFor at h
  cases ho : s.out with
  | none => simp [Sid.chunks, ho] at hk
  | some o =>
    simp only [ho, Option.filter_eq_some_iff, Bool.and_eq_true, Faults.none, Bool.false_or] at h
    have hp := (Output.sharePass_spec c h.2.1.2).2 k (by simpa [Sid.chunks, ho] using hk)
    exact ⟨hp.1, by simpa [Ctx.comOf, ho] using hp.2⟩

theorem framed_spec {s : Sid P A} {j l : ℕ} {pay : Pay P A} {m : P × Msg P A} (h : framed s j l pay = some m) :
    s.party l = some m.1 ∧ m.2 = .frame ⟨s, j, (s.life j).getD 0, l, (s.life l).getD 0, pay⟩ := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨hq, rfl⟩

theorem actOk_join (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A}
    (ha : c.actJoin Faults.none x s = some r) : ActOk c σ pid x r := by
  have hxm := running_mem hx
  simp only [Ctx.actJoin, Faults.none, Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Bool.false_or,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨j, hj, sh, hsh, ⟨⟨⟨hcur, hlife⟩, happ⟩, hmark⟩, rfl⟩ := ha
  have hro : c.committeeOk s.committee = true := by
    simp only [Proc.approvesTask, Proc.has, Bool.and_eq_true, decide_eq_true_eq] at happ
    exact h.facts x hxm _ happ.1.1 _ rfl
  have hm : s.t ≤ s.m := by
    simp only [Ctx.current, Log.isOpen, Proc.lg, Bool.and_eq_true, decide_eq_true_eq] at hcur
    exact h.logs x hxm _ _ (of_decide_eq_true hcur.1.1)
  refine ⟨fun y hy => ?_, ⟨fun s' i H H' h1 h2 hb => ?_, fun s' j1 sh1 j2 sh2 h1 h2 => ?_⟩, fun m hm => ?_,
    fun b hb => by simp at hb⟩
  · simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨party_positionIn hj, hro, shareFor_ok hsh, hlife, hm⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact (h.once x hxm).1 s' i H H' h1 h2 hb
  · simp only [List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · cases h1
      cases h2
      exact ⟨rfl, rfl⟩
    · cases h1
      exact absurd h2 (aboveMark_fresh hmark _ _)
    · cases h2
      exact absurd h1 (aboveMark_fresh hmark _ _)
    · exact (h.once x hxm).2 s' j1 sh1 j2 sh2 h1 h2
  · intro fr hfr
    obtain ⟨l, _, hl⟩ := List.mem_filterMap.1 hm
    obtain ⟨hq, e⟩ := framed_spec hl
    have e' := Msg.frame.inj (hfr.symm.trans e)
    subst e'
    exact ⟨hq, Or.inl rfl⟩

theorem decision_ok (h : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {k : Dec} {e : Entry P A} {y : ℕ × Share A}
    (hy : c.live x s = some y) (he : (x.lg s).decision s k = some e) :
    ∀ s' b sts, e = .deal s' b sts → DealOk c σ s' b sts ∧ c.committeeOk s'.committee = true := by
  intro s' b sts hd
  subst hd
  have hmem := List.mem_of_find?_eq_some he
  have hdec := List.find?_some he
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hdec
  obtain ⟨rfl, -⟩ := hdec
  exact ⟨h.logs x hxm _ _ hmem, (h.facts x hxm _ (live_joined hy)).2.1⟩

theorem actOk_echo (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {k : Dec}
    (ha : c.actEcho Faults.none x s k = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actEcho, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, e, he, -, rfl⟩ := ha
  refine actOk_facts h hx fun z hz => ?_
  rcases List.mem_cons.1 hz with rfl | hz
  · exact ⟨decision_ok h (running_mem hx) hy he, fun k => k⟩
  · have hp := plain_toAll (fun _ => by trivial) z hz
    exact ⟨plain_factOk hp, plain_not_keyed hp⟩

theorem actOk_hold (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {k : Dec}
    (ha : c.actHold Faults.none x s k = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actHold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, e, he, -, rfl⟩ := ha
  refine actOk_facts h hx fun z hz => ?_
  rw [List.mem_singleton.1 hz]
  exact ⟨decision_ok h (running_mem hx) hy he, fun k => k⟩

theorem actOk_send (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {l : ℕ} {pay : Pay P A}
    (ha : c.actSend Faults.none x s l pay = some r) : ActOk c σ pid x r := by
  have hxm := running_mem hx
  simp only [Ctx.actSend, Faults.none, Bool.false_eq_true, if_false, Option.bind_eq_some_iff, List.append_nil,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Proc.has, decide_eq_true_eq] at ha
  obtain ⟨y, hy, hc, rfl⟩ := ha
  refine actOk_plain h hx (by simp [Plain]) (fun m hm fr hfr => ?_) (by simp)
  obtain ⟨hq, e⟩ := framed_spec (Option.mem_toList.1 hm)
  have e' := Msg.frame.inj (hfr.symm.trans e)
  subst e'
  exact ⟨hq, Or.inr ⟨_, (ext_add hx).2, y.2, List.mem_append_right _ (live_joined hy), List.mem_append_right _ hc.1.1⟩⟩

theorem joined_member (h : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {j : ℕ} {sh : Share A}
    (hj : Fact.joined s j sh ∈ x.mem) : j ∈ s.members := by
  obtain ⟨hp, -, -, hl, -⟩ := h.facts x hxm _ hj
  exact List.mem_filter.2 ⟨party_position hp, by simp [hl]⟩

theorem actOk_deal (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b : ℕ} {keys : List (List A)}
    {N : List ℕ} (ha : c.actDeal Faults.none x s b keys N = some r) : ActOk c σ pid x r := by
  have hxm := running_mem hx
  simp only [Ctx.actDeal, Ctx.asDealer, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Faults.none, Bool.false_eq_true, if_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none] at ha
  obtain ⟨y, hy, prev, hprev, ⟨⟨⟨⟨hnone, hlen⟩, hall⟩, hN⟩, hb⟩, rfl⟩ := ha
  have hj := live_joined hy
  obtain ⟨-, hro, hsh, -, hm⟩ := h.facts x hxm _ hj
  have hi := joined_member h hxm hj
  obtain ⟨hpl, hheld⟩ := prevFor_spec hprev
  have hH : HonestWith c s y.1 (c.mkHeader s y.1 prev N keys y.2) keys y.2 :=
    ⟨rfl, hro, hm, hi, ⟨hlen, hall⟩, hN, hsh⟩
  have hb' : (c.mkHeader s y.1 prev N keys y.2).b = b := by
    change prev.length + 1 = b
    omega
  have hP : HeldPrev c x s (c.mkHeader s y.1 prev N keys y.2) := hheld
  have hP' := fun fs => heldPrev_mono (x' := { x with mem := fs ++ x.mem }) (fun _ k => List.mem_append_right _ k) hP
  refine ⟨fun z hz => ?_, onceOk_add_first (s := s) (i := y.1) (H := c.mkHeader s y.1 prev N keys y.2)
    (h.once x hxm) (fun z hz => ?_) fun H' hb'' hm => ?_, fun m hm => by simp at hm, fun b hb => by simp at hb⟩
  · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | ⟨l, _, rfl⟩
    · exact ⟨hP' _, y.1, y.2, List.mem_append_right _ hj, hH⟩
    · exact ⟨⟨y.1, y.2, List.mem_append_right _ hj, fun _ => ⟨keys, by simp⟩⟩,
        fun _ => ⟨_, (ext_add hx).2, keys, y.2, List.mem_append_right _ hj, by simp⟩⟩
    · exact ⟨hP' _, y.1, y.2, List.mem_append_right _ hj, Or.inl ⟨rfl, keys, _, hH⟩⟩
    · exact ⟨hP' _, y.1, y.2, List.mem_append_right _ hj, Or.inl ⟨rfl, keys, _, hH, rfl⟩⟩
    · exact ⟨y.1, y.2, keys, List.mem_append_right _ hj, by simp, rfl, rfl⟩
  · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | ⟨l, _, rfl⟩
    · exact Or.inr fun k => k
    · exact Or.inl rfl
    · exact Or.inr fun k => k
    · exact Or.inr fun k => k
    · exact Or.inr fun k => k
  · obtain ⟨⟨j, sh, hjm, hd⟩, _⟩ := h.facts x hxm _ hm
    obtain ⟨rfl, rfl⟩ := (h.once x hxm).2 _ _ _ _ _ hjm hj
    obtain ⟨keys', hk'⟩ := hd rfl
    exact dealtHd_none hnone _ _ (hb''.trans hb') hk'

theorem goodFacts_ok {s : Sid P A} {i j : ℕ} {sh : Share A} {H : Header P A} {key item : List A}
    (hj : Fact.joined s j sh ∈ x.mem) (hP : c.onHeld Faults.none x s H = true) (hp : c.pass s i H j key item = true) :
    ∀ y ∈ c.goodFacts s i H j key item, FactOk c σ x y ∧ ¬ Keyed y := by
  intro y hy
  simp only [Ctx.goodFacts, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨⟨onHeld_spec hP, j, sh, hj, Or.inr hp⟩, fun k => k⟩
  · exact ⟨⟨onHeld_spec hP, j, sh, hj, Or.inr (Or.inl ⟨key, item, hp, rfl⟩)⟩, fun k => k⟩

theorem actOk_good (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {i : ℕ} {H : Header P A}
    (ha : c.actGood Faults.none x s i H = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actGood, Option.bind_eq_some_iff] at ha
  obtain ⟨y, hy, pay, _, ha⟩ := ha
  cases pay with
  | deal H' key item =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Ctx.passLoose_none] at ha
    obtain ⟨hc, rfl⟩ := ha
    exact actOk_facts h hx (goodFacts_ok (live_joined hy) hc.1.2 hc.2)
  | _ => simp at ha

theorem saysGood_mem {s : Sid P A} {i : ℕ} {H : Header P A} (h : x.saysGood s i H = true) :
    ∃ key item, Fact.good s i H key item ∈ x.mem := by
  simp only [Proc.saysGood, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨g, hg⟩ := h.1
  exact ⟨g.1, g.2, goodOn_mem hg⟩

theorem aboutNow_on {au : P → Signed P A → Bool} {s : Sid P A} {b i j : ℕ} {say : Say P A} (hi : 1 ≤ i)
    (h : ((Ctx.aboutNow Faults.none au x s b j)[i - 1]?).join = some say) :
    Fact.first s i say.hd ∈ x.mem ∧
      (say.good = true ∨ say.done = true → ∃ key item, Fact.good s i say.hd key item ∈ x.mem) := by
  by_cases hs : i ∈ s.positions
  · unfold Ctx.aboutNow at h
    rw [positions_map_get _ hs] at h
    simp only [Option.join_some] at h
    obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨(firstHd_mem hH).1, fun hg => saysGood_mem (hg.elim id fun hd => ?_)⟩
    simp only [Ctx.saysDone, Faults.none, Bool.false_or, Bool.and_eq_true] at hd
    exact hd.1
  · have hn : s.positions.length ≤ i - 1 := by
      rw [positions_length]
      by_contra hc
      exact hs (mem_positions.2 ⟨hi, by omega⟩)
    unfold Ctx.aboutNow at h
    rw [List.getElem?_eq_none (by simpa using hn)] at h
    simp at h

theorem lagged_on {left undone : List ℕ} {about : List (Option (Say P A))} {k : ℕ} {say : Say P A}
    (h : ((lagged left undone about)[k]?).join = some say) :
    ∃ z, (about[k]?).join = some z ∧ z.hd = say.hd ∧ z.good = say.good ∧ (say.done = true → z.done = true) := by
  simp only [lagged, List.getElem?_map, List.getElem?_zipIdx] at h
  cases ha : about[k]? with
  | none => simp [ha] at h
  | some o =>
    simp only [ha, Option.map_some, Option.join_some, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := h
    exact ⟨z, by simp [hz], rfl, rfl, fun hd => (Bool.and_eq_true_iff.1 hd).1⟩

theorem actOk_state (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b : ℕ} {left undone : List ℕ}
    (ha : c.actState Faults.none (c.auth σ) x s b left undone = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actState, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, -, rfl⟩ := ha
  have hp : ∀ (st : Stmt P A), ∀ z ∈ Fact.said st :: toAll s y.1 fun _ => Pay.stmt st, Plain z := fun st z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · trivial
    · exact plain_toAll (fun _ => by trivial) z hz
  refine ⟨fun z hz => plain_factOk (hp _ z hz), onceOk_append (h.once x (running_mem hx))
    fun z hz => plain_not_keyed (hp _ z hz), fun m hm => by simp at hm, fun b' hb st hst => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  simp only [Signed.stmt.injEq] at hst
  subst hst
  refine ⟨_, (ext_add hx).2, rfl, fun i say hi hon => ?_⟩
  obtain ⟨z, hz, e1, e2, e3⟩ := lagged_on hon
  obtain ⟨h1, h2⟩ := aboutNow_on hi hz
  rw [e1] at h1 h2
  exact ⟨List.mem_append_right _ h1, fun g => (h2 (g.imp (e2 ▸ id) e3)).imp fun _ k => k.imp fun _ k' =>
    List.mem_append_right _ k'⟩

theorem actOk_ask (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b i : ℕ}
    (ha : c.actAsk Faults.none (c.auth σ) x s b i = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actAsk, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, hy, H, -, -, rfl⟩ := ha
  refine actOk_facts h hx fun z hz => ?_
  rw [List.mem_singleton.1 hz]
  have hj := h.facts x (running_mem hx) _ (live_joined hy)
  unfold toPosition
  split
  · exact ⟨member_of_life hj.1 hj.2.2.2.1, fun k => k⟩
  · exact ⟨trivial, fun k => k⟩

theorem leafAt_honest {s : Sid P A} {i l h : ℕ} {H : Header P A} {keys : List (List A)} {sh : Share A}
    {lf : Leaf P A} (hH : HonestWith c s i H keys sh) (hl : l ∈ s.members) (hli : l ≠ i) (hh : h ∈ s.members)
    (hat : Ctx.leafAt s H l h = some lf) : lf.sid = s ∧ lf.h = h := by
  rw [leafAt_root hh (hH.rootOf hl hli)] at hat
  cases hat
  exact ⟨rfl, rfl⟩

theorem actOk_answer (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b l : ℕ}
    (ha : c.actAnswer Faults.none (c.auth σ) x s b l = some r) : ActOk c σ pid x r := by
  have hxm := running_mem hx
  simp only [Ctx.actAnswer, Option.bind_eq_some_iff] at ha
  obtain ⟨y, hy, H, hH, pay, hpay, ha⟩ := ha
  cases pay with
  | ask H' ls =>
    have hlm : l ∈ s.members := h.facts x hxm _ (frame_mem hpay).1
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, Faults.none,
      Bool.false_eq_true, if_false, memberSet_spec] at ha
    obtain ⟨⟨⟨⟨-, hni, -⟩, -, hls⟩, -⟩, rfl⟩ := ha
    obtain ⟨keys, hk⟩ := dealtHd_mem hH
    obtain ⟨-, j, sh, hj, hw⟩ := h.facts x hxm _ hk
    obtain ⟨rfl, -⟩ := (h.once x hxm).2 _ _ _ _ _ hj (live_joined hy)
    refine actOk_facts h hx fun z hz => ?_
    rw [List.mem_singleton.1 hz]
    refine toPosition_ok fun lf hlf => ?_
    obtain ⟨l', hl', hat⟩ := List.mem_filterMap.1 hlf
    have hl'' := (List.mem_filter.1 hl').1
    exact leafAt_honest hw (hls l' hl'') (fun e => hni (e ▸ hl'')) hlm hat
  | _ => simp at ha

theorem actOk_forward (h : Inv c σ) (hx : σ.running pid = some x) {s : Sid P A} {b i l : ℕ}
    (ha : c.actForward Faults.none x s b i l = some r) : ActOk c σ pid x r := by
  simp only [Ctx.actForward, Option.bind_eq_some_iff] at ha
  obtain ⟨y, -, H, -, pay, -, ha⟩ := ha
  cases pay with
  | answer b' sts lvs =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Faults.none,
      Bool.false_eq_true, if_false] at ha
    obtain ⟨lf, hlf, -, rfl⟩ := ha
    obtain ⟨-, -, -, -, h1, -, -, h2, -⟩ := leafOk_spec (List.find?_some hlf)
    refine actOk_facts h hx fun z hz => ?_
    rw [List.mem_singleton.1 hz]
    exact toPosition_ok ⟨h1, h2⟩
  | _ => simp at ha

end Dealing

end Gyre.Async
