import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Model.OutputInvDef
import Gyre.Async.Proof.Model.OutputPosition
open Gyre.Async.Basic

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

section look

variable {x : Proc P A} {s : Sid P A}

theorem decodedAt_mem {v : Share A} (h : x.decodedAt s = some v) : Fact.decoded s v ∈ x.mem := by
  unfold Proc.decodedAt at h
  obtain ⟨f, hf, h2⟩ := List.exists_of_findSome?_eq_some h
  cases f <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h2
  simp_all

theorem givenBy_mem {q : P} {v : Share A} (h : x.givenBy q s = some v) : Fact.given q s v ∈ x.mem := by
  unfold Proc.givenBy at h
  obtain ⟨f, hf, h2⟩ := List.exists_of_findSome?_eq_some h
  cases f <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h2
  simp_all

theorem openedAt_mem {st : Step} {xs : List A} (h : x.openedAt s st = some xs) : Fact.opened s st xs ∈ x.mem := by
  unfold Proc.openedAt at h
  obtain ⟨f, hf, h2⟩ := List.exists_of_findSome?_eq_some h
  cases f <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h2
  simp_all

theorem ptsOn_mem {i : ℕ} {H : Header P A} {xs : List A} (h : x.ptsOn s i H = some xs) :
    Fact.pts s i H xs ∈ x.mem := by
  unfold Proc.ptsOn at h
  obtain ⟨f, hf, h2⟩ := List.exists_of_findSome?_eq_some h
  cases f <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h2
  simp_all

end look

variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

abbrev grown (x : Proc P A) (r : Res P A) : Proc P A := { x with mem := r.facts ++ x.mem }

variable (c) in
def ActOk (σ : State P A) (pid : ℕ) (x : Proc P A) (r : Res P A) : Prop :=
  (∀ f ∈ r.facts, FactOk c (σ.add pid x r) (grown x r) f) ∧ (∀ b ∈ r.sigs, SigOk c (grown x r) b) ∧
    ∀ p ∈ r.posts, PostOk c (grown x r) p

theorem mem_grown {f : Fact P A} (h : f ∈ x.mem) : f ∈ (grown x r).mem := List.mem_append_right _ h

theorem ok_quiet {L : List ℕ} (h1 : ∀ y ∈ r.facts, Basic.factKind y ∈ L) (hL : ∀ n ∈ L, n ∉ [0, 1, 2, 15, 19, 20])
    (h2 : r.posts = []) (h3 : ∀ b ∈ r.sigs, ∃ st, b = .stmt st) : ActOk c σ pid x r := by
  refine ⟨fun f hf => factOk_of_kind (hL _ (h1 f hf)), fun b hb => ?_, by simp [h2]⟩
  obtain ⟨st, rfl⟩ := h3 b hb
  trivial

theorem auth_spec {p : P} {b : Signed P A} (h : c.auth σ p b = true) : c.cor p = true ∨ σ.SignedBy p b := by
  simp only [Ctx.auth, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact h.imp_right fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩

theorem committee_of_task (hI : Inv c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} (h : x.approvesTask s = true) :
    c.committeeOk s.committee = true := by
  simp only [Proc.approvesTask, Proc.has, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hI.facts pid x hx _ h.1.1

theorem framed_ok {s : Sid P A} {j l : ℕ} {pay : Pay P A} {p : P × Msg P A} (h : framed s j l pay = some p) :
    PostOk c x p := by
  obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h
  trivial

theorem ok_join (hI : Inv c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A}
    (h : c.actJoin Faults.none x s = some r) : ActOk c σ pid x r := by
  obtain ⟨j, sh, hj, -, -, -, ht, -, rfl⟩ := Basic.actJoin_some h
  refine ⟨fun f hf => ?_, by simp, fun p hp => ?_⟩
  · rw [List.mem_singleton.1 hf]
    exact ⟨party_positionIn hj, committee_of_task hI hx ht⟩
  · obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 hp
    exact framed_ok hl

theorem ok_echo {s : Sid P A} {k : Dec} (h : c.act Faults.none (c.auth σ) x (.echo s k) = some r) :
    ActOk c σ pid x r := by
  have hk := Basic.act_kinds h
  obtain ⟨y, e, -, -, -, -, rfl⟩ := Basic.actEcho_some h
  exact ok_quiet hk (by simp [Basic.actKinds]) rfl (by simp)

theorem ok_hold {s : Sid P A} {k : Dec} (h : c.actHold Faults.none x s k = some r) : ActOk c σ pid x r := by
  obtain ⟨y, e, hy, he, hc, -, -, rfl⟩ := Basic.actHold_some h
  obtain ⟨h1, h2⟩ := Basic.decision_some he
  refine ⟨fun f hf => ?_, by simp, by simp⟩
  rw [List.mem_singleton.1 hf]
  refine ⟨⟨s.hd.sequencer, h1⟩, mem_grown (hc.resolve_left Bool.false_ne_true), fun s' k' e' => ?_⟩
  cases h2.symm.trans e'
  exact ⟨y.1, y.2, mem_grown (Basic.live_some hy).2⟩

theorem ok_send {s : Sid P A} {l : ℕ} {pay : Pay P A} (h : c.actSend Faults.none x s l pay = some r) :
    ActOk c σ pid x r := by
  obtain ⟨y, -, -, -, -, rfl⟩ := Basic.actSend_some h
  exact ⟨fun f hf => by rw [List.mem_singleton.1 hf]; trivial, by simp,
    fun p hp => framed_ok (Option.mem_toList.1 (by simpa [Faults.none] using hp))⟩

theorem ok_give (hI : Inv c σ) (hx : σ.procs[pid]? = some x) {s : Sid P A} {j : ℕ}
    (h : c.actGive Faults.none x s j = some r) : ActOk c σ pid x r := by
  obtain ⟨y, pub, q, hy, hg, hq, rfl⟩ := actGive_some h
  have hj := (Basic.live_some hy).2
  refine ⟨fun f hf => ?_, by simp, fun p hp => ?_⟩
  · rcases List.mem_cons.1 hf with rfl | hf
    · trivial
    · split_ifs at hf with hc
      · rw [List.mem_singleton.1 hf]
        refine ⟨(hI.facts pid x hx _ hj).2, j, hc.1 ▸ hq, Or.inr ⟨⟨pid, x.party, q, .give s j _⟩, ?_, hc.1.symm, rfl⟩⟩
        simp [State.add]
      · simp at hf
  · simp only [Faults.none, Bool.false_eq_true, if_false, List.mem_singleton] at hp
    subst hp
    refine ⟨hq, y.1, y.2, pub, c.myPt x s, mem_grown hj, by simp, rfl, fun D hD d hd => ?_⟩
    simp only [Ctx.gate, Option.filter_eq_some_iff, Bool.and_eq_true, Faults.none, Bool.false_or,
      List.all_eq_true] at hg
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (hg.2.2 D hD d hd)
    exact ⟨xs, mem_grown (ptsOn_mem hxs), fun w => by simp only [Ctx.myPt, hxs, Option.getD_some]⟩

theorem ok_decode {s : Sid P A} {js : List ℕ} (h : c.actDecode Faults.none x s js = some r) : ActOk c σ pid x r := by
  obtain ⟨h0, h1, h2, h3, rfl⟩ := actDecode_some h
  have hd : Ctx.giveDeg Faults.none s js = s.f := rfl
  rw [hd] at h3 ⊢
  simp only [Faults.none, Bool.false_or] at h0 h1 h3
  simp only [Ctx.quorum, Faults.none, Bool.false_eq_true, if_false, Bool.false_and, Bool.or_false,
    decide_eq_true_eq] at h2
  refine ⟨fun f hf => ?_, by simp, by simp⟩
  rw [List.mem_singleton.1 hf]
  refine ⟨js, Ctx.givenVec Faults.none x s, by rw [memberSet, h0, h1]; rfl, h2.ge, h3, rfl, fun i hi => ?_⟩
  simp only [Ctx.onDeg, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  have hl := (h3 i hi).1
  have hv : Ctx.givenVec Faults.none x s i = (((s.party i).bind fun q => x.givenBy q s).map flat).getD [] := by
    simp only [Ctx.givenVec, Faults.none, Bool.false_eq_true, if_false, Option.or_none]
  rw [hv] at hl ⊢
  cases e : (s.party i).bind fun q => x.givenBy q s with
  | none =>
    rw [e] at hl
    simp only [Option.map_none, Option.getD_none, List.length_nil, Sid.chunks'] at hl
    split_ifs at hl
  | some g =>
    obtain ⟨q, hq, hg⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨q, g, hq, mem_grown (givenBy_mem hg), rfl⟩

theorem ok_signObj {s : Sid P A} {b : Signed P A} (h : Ctx.signObj x s b = some r) (hb : SigOk c (grown x r) b) :
    ActOk c σ pid x r := by
  have e := signObj_some h
  refine ⟨fun f hf => ?_, fun b' hb' => ?_, fun p hp => ?_⟩
  · rw [e] at hf
    rw [List.mem_singleton.1 hf]
    trivial
  · rw [e] at hb'
    rw [List.mem_singleton.1 hb']
    exact hb
  · rw [e] at hp
    simp only [toParties, List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨l, -, q, -, rfl⟩ := hp
    trivial

theorem ok_ack {s : Sid P A} (h : c.actAck Faults.none x s = some r) : ActOk c σ pid x r := by
  obtain ⟨j, v, hj, hv, -, h⟩ := actAck_some h
  exact ok_signObj h ⟨j, v, hj, mem_grown (decodedAt_mem hv), rfl⟩

theorem ok_cert {s : Sid P A} (h : c.actEndorse Faults.none x s = some r) : ActOk c σ pid x r := by
  obtain ⟨y, acks, z, hy, ha, hz, h⟩ := actShow_some h
  obtain ⟨h1, h2, -⟩ := reshareOpened_some (hz rfl)
  exact ok_signObj h ⟨⟨y.1, y.2, mem_grown (Basic.live_some hy).2⟩, acks, z.1, z.2.1, z.2.2,
    mem_grown (Basic.gateFix_held rfl ha),
    mem_grown (openedAt_mem h1),
    fun e => ⟨mem_grown (openedAt_mem (h2 e).1), mem_grown (openedAt_mem (h2 e).2)⟩, rfl⟩

theorem ok_holdOut (hI : Inv c σ) (hx : σ.procs[pid]? = some x) {o : Out P A} {ro : Committee P} {js : List ℕ}
    (h : Ctx.actHoldOut Faults.none (c.auth σ) x o ro js = some r) : ActOk c σ pid x r := by
  obtain ⟨h1, ⟨h2, h4⟩, rfl⟩ := actHoldOut_some h
  simp only [Faults.none, Bool.false_or, Proc.has, decide_eq_true_eq] at h1
  simp only [Faults.none, Bool.false_eq_true, if_false, Bool.false_and, Bool.or_false, Ctx.signedBy, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h2 h4
  refine ⟨fun f hf => ?_, by simp, by simp⟩
  rw [List.mem_singleton.1 hf]
  obtain ⟨j, hj, p, hp, hc⟩ := exists_honest c (hI.facts pid x hx _ h1) h2.1.1 h4
  have h3 := h2.2 j hj
  rw [hp] at h3
  rcases auth_spec h3 with k | k
  · rw [hc] at k
    cases k
  · exact ⟨p, hc, k⟩

theorem act_ok (hI : Inv c σ) (hx : σ.procs[pid]? = some x) {a : Local P A}
    (h : c.act Faults.none (c.auth σ) x a = some r) : ActOk c σ pid x r := by
  cases a with
  | deal a =>
    obtain ⟨h1, h2, h3⟩ := Basic.deal_adds h
    exact ok_quiet h1.kinds (by cases a <;> simp [Basic.dealKinds]) h2 fun b hb => (h3 b hb).imp fun _ k => k.1
  | arith a =>
    obtain ⟨h1, h2, h3⟩ := Basic.calc_adds h
    exact ok_quiet h1.kinds (by simp [Basic.calcKinds]) h2 (by simp [h3])
  | attempts a =>
    obtain ⟨h1, h2, h3⟩ := attempt_adds h
    exact ok_quiet h1.kinds (by simp) h2 (by simp [h3])
  | join s => exact ok_join hI hx h
  | echo s k => exact ok_echo h
  | hold s k => exact ok_hold h
  | send s l pay => exact ok_send h
  | out a =>
    cases a with
    | give s j => exact ok_give hI hx h
    | decode s js => exact ok_decode h
    | ack s => exact ok_ack h
    | endorse s => exact ok_cert h
    | holdOut o ro js => exact ok_holdOut hI hx h

end Output

end Gyre.Async
