import Gyre.Async.Proof.Model.OpeningAlg
import Gyre.Async.Proof.Model.OpeningGate
import Gyre.Async.Proof.Model.OutputActs
import Gyre.Async.Statement.Model.Taken

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem ok_send (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {l : ℕ} {pay : Pay P A}
    (ha : c.actSend Faults.none x s l pay = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actSend, flag_off, Bool.false_eq_true, if_false, List.append_nil, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at ha
  obtain ⟨y, hy, ⟨⟨hmade, -⟩, -⟩, rfl⟩ := ha
  obtain ⟨-, hj⟩ := live_spec hy
  have hmo : MadeOk c σ x s l pay := H.inv.facts x hxm (.made s l pay) (by simpa [Proc.has] using hmade)
  refine ⟨fun z hz => ?_, fun m hm => ?_, fun s st run j pf k => by simp at k⟩
  · rw [List.mem_singleton.1 hz]
    trivial
  · simp only [framed, Option.mem_toList, Option.map_eq_some_iff] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    rintro _ ⟨⟩
    cases ho : openFrame pay
    · exact ⟨hq, payOk_plain ho, fun st run pf e => by rw [proves_plain ho] at e; cases e⟩
    · obtain ⟨j, sh, hj', hp, hpr⟩ := hmo ho
      obtain ⟨-, rfl, -⟩ := H.oneProc pid pid x x hx hx s j sh y.1 y.2 hj' hj (Or.inr rfl)
      exact ⟨hq, hp, fun st run pf e => had_of_mem hxm (hpr st run pf e)⟩

theorem ok_start (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {st : Step} {pub : Pub P A} {j : ℕ}
    {sh : Share A} (hj : .joined s j sh ∈ x.mem) (hg : c.gate Faults.none x s st 1 = some pub) {pay : ℕ → Pay P A}
    (hp : ∀ l, PayOk c σ s j l (pay l)) (hpr : ∀ l, proves (pay l) = none) :
    AddsOk c σ pid x
      { facts := .used s st 1 pub ::
          if c.stepVals Faults.none s pub st (c.myPt x s) = [] then [.opened s st []] else toAll s j pay } := by
  split_ifs with hxs
  · refine addsOk_facts (List.forall_mem_cons.2 ⟨factOk_with (gate_used H hxm hg),
      List.forall_mem_singleton.2 (opened_nil (gate_one H hxm hj hg).1 hxs)⟩) fun _ _ _ _ _ k => by simp at k
  · exact addsOk_all hj (gate_used H hxm hg) (by simp) hp hpr

theorem ok_toKings (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step}
    (ha : c.actToKings Faults.none x s st = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actToKings, Ctx.stepPt_none, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, flag_off,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨y, hy, pub, hg, hguard, rfl⟩ := ha
  obtain ⟨hpre, hag⟩ := gate_one H hxm (live_spec hy).2 hg
  exact ok_start H hxm (live_spec hy).2 hg (fun l => ⟨pub, hpre, hguard.1.2, by rw [stepVals_congr hag]⟩) fun _ => rfl

theorem ok_showPts (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step}
    (ha : c.actShowPts Faults.none x s st = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actShowPts, Ctx.stepPt_none, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, flag_off,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨y, hy, pub, hg, hguard, rfl⟩ := ha
  obtain ⟨hpre, hag⟩ := gate_one H hxm (live_spec hy).2 hg
  exact ok_start H hxm (live_spec hy).2 hg (fun l => ⟨pub, hpre, hguard.1, by rw [stepVals_congr hag]⟩) fun _ => rfl

theorem live_committee (H : Premises c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {y : ℕ × Share A} (hy : c.live x s = some y) :
    c.committeeOk s.committee = true := (H.joinedOk s ⟨_, _, had_of_mem hxm (live_spec hy).2⟩).1

theorem ok_king (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {js : List ℕ} {m : ℕ}
    (ha : c.actKing Faults.none x s st js m = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true] at ha
  obtain ⟨y, hy, ⟨-, hdec⟩, rfl⟩ := ha
  obtain ⟨hjs, hq, hsome, hon⟩ := decodes_spec hdec
  have hj := (live_spec hy).2
  have hro := live_committee H hxm hy
  obtain ⟨h0, h0j, h0h⟩ := exists_honest c hro hjs hq
  obtain ⟨xs0, e0⟩ := hsome h0 h0j
  obtain ⟨pub, hpub, hmode, -⟩ := got_true H hx hj (vecOf_toKing e0) rfl h0h
  have hz := king_true c Faults.none hro pub st (by rw [hmode]; simp) y.1 hjs hq (fun h hhj hhon => by
    obtain ⟨xs, hxs⟩ := hsome h hhj
    obtain ⟨pub', hp', -, e⟩ := got_true H hx hj (vecOf_toKing hxs) rfl hhon
    simp only [hxs, Option.getD_some, e, presc_unique H.good H.oneDec hp' hpub]) hon
  exact addsOk_all hj trivial (by simp) (fun _ => ⟨pub, hpub, Or.inl ⟨rfl, hmode⟩, hz⟩) fun _ => rfl

theorem ok_opened (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {run : ℕ} {js : List ℕ}
    {cols : List (List A)} (ha : c.actOpened Faults.none x s st run js cols = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actOpened, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    flag_off, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
  obtain ⟨y, hy, ⟨⟨⟨⟨-, hjs⟩, hlen⟩, hcols⟩, hk⟩, rfl⟩ := ha
  have hj := (live_spec hy).2
  have hro := live_committee H hxm hy
  have hq : 2 * s.f + 1 ≤ js.length := by simpa [Ctx.quorum, Faults.none] using hlen.ge
  obtain ⟨k0, k0j, k0h⟩ := exists_honest c hro hjs hq
  obtain ⟨pub, hpub, -⟩ := got_true H hx hj (vecOf_fromKing (hk k0 k0j)) rfl k0h
  refine addsOk_one ⟨pub, hpub, opened_true c hro hjs hq hcols fun k hkj hkon => ?_⟩ (by simp)
  obtain ⟨pub', hp', -, e'⟩ := got_true H hx hj (vecOf_fromKing (hk k hkj)) rfl hkon
  rw [e', presc_unique H.good H.oneDec hp' hpub]

theorem ok_showDec (H : Premises c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {st : Step} {js : List ℕ}
    {m : ℕ} (ha : c.actShowDec Faults.none x s st js m = some r) : AddsOk c σ pid x r := by
  have hxm := List.mem_of_getElem? hx
  simp only [Ctx.actShowDec, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true] at ha
  obtain ⟨y, hy, ⟨-, hdec⟩, rfl⟩ := ha
  obtain ⟨hjs, hq, hsome, hon⟩ := decodes_spec hdec
  have hj := (live_spec hy).2
  have hro := live_committee H hxm hy
  obtain ⟨h0, h0j, h0h⟩ := exists_honest c hro hjs hq
  obtain ⟨xs0, e0⟩ := hsome h0 h0j
  obtain ⟨pub, hpub, hmode, -⟩ := got_true H hx hj (vecOf_shown e0) rfl h0h
  have hz := show_true c Faults.none hro pub st (by rw [hmode]; simp) hjs hq (fun h hhj hhon => by
    obtain ⟨xs, hxs⟩ := hsome h hhj
    obtain ⟨pub', hp', -, e⟩ := got_true H hx hj (vecOf_shown hxs) rfl hhon
    simp only [hxs, Option.getD_some, e, presc_unique H.good H.oneDec hp' hpub]) hon
  exact addsOk_one ⟨pub, hpub, by rw [hz]⟩ (by simp)

theorem outcome_spec (hG : c.Good) (hD : σ.OneDecision) (I : Inv c σ) (hxm : x ∈ σ.procs) {s : Sid P A} {b j : ℕ}
    {o : Option A} (h : c.outcome Faults.none x s b = some (j, o)) :
    ∃ pub, c.Prescribed Faults.none σ s (.lam b) pub ∧ j = pub.msgs.length ∧ ∃ m, pub.msg = some m ∧
      c.attemptResult s (c.shapeOn Faults.none s pub) m
        (valsAt ((.lam b, padded s.f (c.stepVals Faults.none s pub (.lam b) (c.truePt s 0))) :: pub.vals)) b = o := by
  simp only [Ctx.outcome, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨pub, hp, xs, hxs, m, hm, rfl, rfl⟩ := h
  have hv := ((I.facts x hxm _ (startedOn_mem hp)).1.resolve_right fun k => absurd k.1 (by decide)).2
  obtain ⟨pub0, h0, hx0⟩ := I.facts x hxm _ (openedAt_mem hxs)
  obtain rfl := presc_unique hG hD h0 hv
  exact ⟨pub0, hv, rfl, m, hm, by rw [← hx0]⟩

theorem ok_attempt (H : Premises c σ) (hx : σ.procs[pid]? = some x) {au : P → Signed P A → Bool} {a : AttemptAct P A}
    (ha : c.actAttempt Faults.none au x a = some r) : AddsOk c σ pid x r := by
  obtain ⟨s, b, y, j, sg, -, -, ho, rfl⟩ := Calc.attempt_adds ha
  exact addsOk_one ⟨b, outcome_spec H.good H.oneDec H.inv (List.mem_of_getElem? hx) ho⟩ (by simp)

theorem ok_out (H : Premises c σ) (hx : σ.procs[pid]? = some x) {au : P → Signed P A → Bool} {a : OutAct P A}
    (ha : c.actOut Faults.none au x a = some r) : AddsOk c σ pid x r := by
  obtain ⟨h1, h2, -⟩ := Output.actOut_adds ha
  refine ⟨fun z hz => ?_, fun m hm fr e => absurd e (h2 m hm fr), fun s st run j pf k => (h1 _ k).elim⟩
  have k := h1 z hz
  cases z
  case used s st run pub =>
    cases a
    case give s' j =>
      obtain ⟨y, pub', q, -, hg, -, rfl⟩ := Output.actGive_some ha
      rcases List.mem_cons.1 hz with e | hz
      · cases e
        exact factOk_with (gate_used H (List.mem_of_getElem? hx) hg)
      · split_ifs at hz <;> simp at hz
    case decode s' js =>
      obtain ⟨-, -, -, -, rfl⟩ := Output.actDecode_some ha
      simp at hz
    case ack s' =>
      obtain ⟨j, v, -, -, -, h⟩ := Output.actAck_some ha
      rw [Output.signObj_some h] at hz
      simp at hz
    case endorse s' =>
      obtain ⟨y, acks, z, -, -, -, h⟩ := Output.actShow_some ha
      rw [Output.signObj_some h] at hz
      simp at hz
    case holdOut o ro js =>
      obtain ⟨-, -, rfl⟩ := Output.actHoldOut_some ha
      simp at hz
  all_goals trivial

theorem ok_take (H : Premises c σ) {q : P} {m : Msg P A} (hsrc : c.cor q = true ∨ ∃ y ∈ σ.net, y.x.2 = m) :
    AddsOk c σ pid x { facts := c.take Faults.none (c.auth σ) x q m } := by
  cases m
  case frame fr =>
    refine addsOk_facts (fun z hz => ?_) fun s st run j pf k => ?_
    · obtain ⟨⟨w, hw, hw1⟩, hq, rfl | ⟨Hd, rfl⟩⟩ := takeFrame_spec hz
      · intro _ hh
        rcases hsrc with hc | ⟨y, hy, e2⟩
        · simp [Ctx.honest, hq, hc] at hh
        · obtain ⟨-, k1, k2⟩ := H.inv.net y hy fr e2
          rw [← hw1] at k1
          exact ⟨w.1, w.2, List.mem_append_right _ (live_spec hw).2, k1, fun st run pf e => Or.inr (k2 st run pf e)⟩
      · trivial
    · obtain ⟨-, -, e | ⟨H, e⟩⟩ := takeFrame_spec k <;> cases e
  case give s j v =>
    refine addsOk_plain (fun z hz => ?_) (by simp)
    simp only [Ctx.take, Ctx.takeGive] at hz
    split_ifs at hz
    · rw [List.mem_singleton.1 hz]
      rfl
    · simp at hz
  case obj q' b => exact addsOk_plain (by simp [Ctx.take]) (by simp)

end Opening

end Gyre.Async
