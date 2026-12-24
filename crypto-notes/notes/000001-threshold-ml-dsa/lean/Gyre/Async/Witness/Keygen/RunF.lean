import Gyre.Async.Proof.Runs.RunMul
import Gyre.Async.Proof.Runs.RunOutBase
import Gyre.Async.Proof.Runs.RunOutFix
import Gyre.Async.Proof.Runs.RunAttemptMsg
import Gyre.Async.Proof.Runs.RunAttemptShow
import Gyre.Async.Witness.Keygen.RunA
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}
section
variable {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}
theorem show_step_len {pub : Pub ℕ A} {st : Step} (h : Four4 c σ s D p x) (hN : 4 ≤ c.I.N)
    (hf : ∀ j ∈ positions4, Fresh (x j) s st) (hg : ∀ j ∈ positions4, c.gate Faults.none (x j) s st 1 = some pub)
    (hp : pub.deals = [D]) (hm : c.modeOn Faults.none s pub st = .shw) (hne : trueVals c s pub st 0 ≠ []) :
    ∃ σ', Upto c Faults.none 1000 σ σ' ∧ (c.NoLuck σ → c.NoLuck σ') ∧ ∃ Y : ℕ → List (Fact ℕ A),
      (∀ j ∈ positions4, σ'.running (p j) = some (addMem (Y j) (x j))) ∧
      (∀ j ∈ positions4, Fact.opened s st (padded s.f (trueVals c s pub st 0)) ∈ Y j) ∧
      (∀ j ∈ positions4, ∀ xs, Fact.opened s st xs ∈ Y j → xs = padded s.f (trueVals c s pub st 0)) ∧
      (∀ j ∈ positions4, StepFacts s st (Y j)) ∧ (∀ j ∈ positions4, Fact.used s st 1 pub ∈ Y j) ∧
      Fact.got s 1 (.shown st (trueVals c s pub st 1)) ∈ Y 2 ∧ σ'.procs.length = σ.procs.length ∧
      ∀ j ∈ positions4, (addMem (Y j) (x j)).startedOn s st 1 = some pub := by
  obtain ⟨h4, hinj, hrun, hcalm⟩ := h
  have hmem4 : s.members = positions4 := h4.2.2
  obtain ⟨σ1, s1, hrun1, -, -, hlen1, -, hL1⟩ := members_act (c := c) hinj hrun
    (fun _ => .arith (.showPts s st)) (showRes c s pub st)
    (fun j hj => act_showPts (hcalm j hj) (hf j hj) (hg j hj) hp hm hne _) (fun _ _ => rfl)
  set V := fun j => trueVals c s pub st j with hV
  have hlive0 : ∀ j ∈ positions4, ∃ sh, c.live (x j) s = some (j, sh) := fun j hj => (hcalm j hj).live
  have hnj : ∀ {ys : List (Fact ℕ A)}, StepFacts s st ys → ∀ z ∈ ys, ∀ s' j' sh, z ≠ .joined s' j' sh :=
    fun hy z hz => (calm_of_step (hy z hz).1).1
  set y1 := fun j => addMem (showRes c s pub st j).facts (x j) with hy1
  obtain ⟨σ2, s2, G2, hrun2, hmem2, hchar2, -, -, hlen2, -, hL2⟩ := members_deliver (c := c) (σ := σ1) (y := y1)
    s (fun j _ => .shown st (V j)) hinj hrun1
    (fun j hj => by rw [hy1, live_addMem (hnj (showRes_facts c s pub st j))]; exact hlive0 j hj)
    (fun j hj => (hcalm j hj).party)
    (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy1, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (List.mem_cons_of_mem _ (made_mem_toAll (fun _ => Pay.shown st (V q.1)) (hmem4 ▸ hk) (Ne.symm hjk))))
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy1, has_addMem, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨fun hm' => ?_, ?_⟩
      · simp only [showRes, List.mem_cons, reduceCtorEq, false_or] at hm'
        rcases mem_toAll hm' with e | ⟨l, -, -, e⟩ <;> cases e
      · simp only [Proc.has, decide_eq_false_iff_not]
        intro hm'
        exact hf q.1 hj _ hm' rfl)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy1, frames_addMem]
      intro e
      exact (hcalm q.1 hj).greeted q.2 (hmem4 ▸ hk) (Ne.symm hjk) (List.append_eq_nil_iff.1 e).2)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      refine frame_addMem_none ((hf q.2 hk).frame_none rfl) fun pay' hp' => ?_
      simp only [showRes, List.mem_cons, reduceCtorEq, false_or] at hp'
      rcases mem_toAll hp' with e | ⟨l, -, -, e⟩
      · exact absurd (Fact.got.inj e).2.1 hjk
      · cases e)
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG2 : ∀ k ∈ positions4, StepFacts s st (G2 k) := fun k hk =>
    stepFacts_round (pay := fun j _ => Pay.shown st (V j)) (fun _ _ => rfl) (hchar2 k hk)
  set y2 := fun k => addMem (G2 k) (y1 k) with hy2
  have hlive2 : ∀ k ∈ positions4, ∃ sh, c.live (y2 k) s = some (k, sh) := fun k hk => by
    rw [hy2, live_addMem (hnj (hG2 k hk)), hy1, live_addMem (hnj (showRes_facts c s pub st k))]
    exact hlive0 k hk
  have hused2 : ∀ k ∈ positions4, (y2 k).usedStep s st 1 = true := fun k hk => by
    simp only [Proc.usedStep, List.any_eq_true]
    refine ⟨.used s st 1 pub, ?_, by simp⟩
    simp [hy2, hy1, addMem, showRes]
  have hnoOpen : ∀ k ∈ positions4, ∀ xs, Fact.opened s st xs ∉ G2 k ++ (showRes c s pub st k).facts := by
    intro k hk xs hz
    rcases List.mem_append.1 hz with hz | hz
    · rcases hchar2 k hk _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · simp only [showRes, List.mem_cons, reduceCtorEq, false_or] at hz
      rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
  have hopen2 : ∀ k ∈ positions4, (y2 k).openedAt s st = none := fun k hk => by
    simp only [Proc.openedAt, List.findSome?_eq_none_iff]
    intro z hz
    cases z with
    | opened s' st' xs =>
      simp only
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        exfalso
        simp only [hy2, hy1, addMem_addMem] at hz
        rcases mem_layers hz with hz | hz
        · exact hnoOpen k hk _ hz
        · exact hf k hk _ hz rfl
      · rfl
    | _ => rfl
  have hvec2 : ∀ k ∈ positions4, ∀ h ∈ [1, 2, 3], (y2 k).vecOf s h (16, some st, 1, 0) = some (V h) := by
    intro k hk h hh
    have hh4 : h ∈ positions4 := by simp at hh ⊢; omega
    have hfr : (y2 k).frame s h (Pay.shown (P := ℕ) st (V h)).name = some (.shown st (V h)) := by
      refine frame_of_unique ?_ fun pay' hp' hn' => ?_
      · by_cases e : h = k
        · subst e
          simp only [hy2, hy1, addMem, List.mem_append]
          exact .inr (.inl (List.mem_cons_of_mem _ (got_mem_toAll (fun _ => Pay.shown st (V h)) (hmem4 ▸ hk))))
        · simp only [hy2, addMem, List.mem_append]
          exact .inl (hmem2 (h, k) (mem_pairs4.2 ⟨hh4, hk, e⟩))
      · rcases mem_layers hp' with hz | hz
        · rcases hchar2 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        · rcases mem_layers hz with hz | hz
          · simp only [showRes, List.mem_cons, reduceCtorEq, false_or] at hz
            rcases mem_toAll hz with e | ⟨l, -, -, e⟩
            · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
            · cases e
          · exact (hf k hk _ hz (by simp only [stepOfFact, hn']; rfl)).elim
    unfold Proc.vecOf
    rw [show (16, some st, 1, 0) = (Pay.shown (P := ℕ) st (V h)).name from rfl, hfr]
    rfl
  obtain ⟨σ3, s3, hrun3, -, -, hlen3, -, hL3⟩ := members_act (c := c) (x := y2) hinj
    (fun k hk => by rw [hrun2 k hk]) (fun _ => .arith (.showDec s st [1, 2, 3] (V 0).length))
    (fun _ => { facts := [.opened s st (padded s.f (V 0))] })
    (fun j hj => act_showDec h4 hN (hlive2 j hj) (hused2 j hj) (hopen2 j hj) hm (hvec2 j hj) _) (fun _ _ => rfl)
  have hO : StepFacts s st [Fact.opened s st (padded s.f (V 0))] := fun z hz => by
    simp at hz; subst hz; simp [stepOfFact, loud]
  refine ⟨σ3, (s1.trans (s2.trans s3)).mono, fun hL => ?_,
    fun j => [.opened s st (padded s.f (V 0))] ++ (G2 j ++ (showRes c s pub st j).facts), fun j hj => ?_,
    fun j hj => List.mem_append_left _ (List.mem_singleton_self _), fun j hj xs hxs => ?_,
    fun j hj => hO.append ((hG2 j hj).append (showRes_facts c s pub st j)),
    fun j hj => List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self),
    List.mem_append_right _ (List.mem_append_left _ (hmem2 (1, 2) (by decide))), by rw [hlen3, hlen2, hlen1],
    fun j hj => startedOn_of (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))
      fun pub' hz => by
        rcases mem_layers hz with hz | hz
        · rcases List.mem_append.1 hz with hz | hz
          · simp at hz
          rcases List.mem_append.1 hz with hz | hz
          · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
          · simp only [showRes, List.mem_cons] at hz
            rcases hz with e | hz
            · cases e; rfl
            · rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
        · exact (hf j hj _ hz rfl).elim⟩
  · exact hL3 (hL2 (hL1 hL fun j hj y hy => (showRes_facts c s pub st j y hy).2)) fun j hj y hy => (hO y hy).2
  · rw [hrun3 j hj]
    simp only [hy2, hy1, addMem_addMem]
  · rcases List.mem_append.1 hxs with hz | hz
    · simpa using hz
    · exact (hnoOpen j hj _ hz).elim
theorem approve_len (h : Four4 c σ s D p x) (key : A × A) (m : ℕ) : ∃ τ, Upto c Faults.none 4 σ τ ∧
    (c.NoLuck σ → c.NoLuck τ) ∧ τ.procs.length = σ.procs.length ∧ Four4 c τ s D p (fun j => addMem [.ok (.msg key m)] (x j)) := by
  obtain ⟨τ, h1, h2, -, -, h3, -, L⟩ := seq4 (n := 1) (c := c) (y' := fun j => addMem [.ok (.msg key m)] (x j)) h.inj h.run
    fun j _ τ hx _ => ⟨_, Upto.act (step_approve (y := .msg key m) hx rfl), running_add_self hx,
      fun _ hn => running_add_other hn, by simp [State.add], by simp [State.add], by simp [State.add],
      fun hL => noLuck_add hx hL (by simp [loud])⟩
  exact ⟨τ, h1, L, h3, h.four, h.inj, h2, fun j hj => (h.calm j hj).addMem (by simp)⟩
end
theorem msg_phase_len {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {m : ℕ} {key : A × A} (h : Four4 c σ s D p x)
    (hr : s.committee = r4) (hk : s.hd.kind = .sign) (hkey : s.key = some key) (hw : 1 ≤ c.maxAttemptSets s)
    (hf : ∀ j ∈ positions4, ((x j).lg s).decision s (.msg 1) = none) (hm : ∀ j ∈ positions4, ∀ y ∈ (x j).mem, DealOnly y)
    (hok : ∀ j ∈ positions4, (x j).has (.ok (.msg key m)) = true) :
    ∃ (τ : State ℕ A) (Z : ℕ → List (Fact ℕ A)), Upto c Faults.none 1000 σ τ ∧ (c.NoLuck σ → c.NoLuck τ) ∧
      τ.procs.length = σ.procs.length ∧ Four4 c τ s D p (fun j => addMem (Z j) (readProc (x j) s.hd.sequencer (.msg s 1 m))) ∧
      ∀ j ∈ positions4, (∀ y ∈ Z j, EchoFact s (.msg s 1 m) y) ∧
        (addMem (Z j) (readProc (x j) s.hd.sequencer (.msg s 1 m))).heldDec s (.msg 1) =
          some (.msg s 1 m) := by
  set e : Entry ℕ A := .msg s 1 m with he
  have hmem : s.members = positions4 := h.four.2.2
  set x1 := fun j => readProc (x j) s.hd.sequencer e with hx1
  set E : ℕ → List (Fact ℕ A) := fun j => .echoed e :: toAll s j fun _ => .echo e with hE
  have c1 : ∀ j ∈ positions4, CalmAt c s D j (x1 j) := fun j hj => (h.calm j hj).readMsg m
  have hdec : ∀ j ∈ positions4, ∀ ys, ((addMem ys (x1 j)).lg s).decision s (.msg 1) = some e := fun j hj ys => by
    have := hf j hj
    simp only [Proc.lg, Log.decision] at this
    simp only [Proc.lg, addMem, hx1, readProc, logWith, Log.decision, if_true, List.find?_append, this]
    simp [he, Entry.dec]
  have hno : ∀ j ∈ positions4, ∀ y ∈ (x1 j).mem, ¬ EchoFact s e y := fun j hj y hy hy' => by
    have := hm j hj y hy
    rcases hy' with rfl | rfl | ⟨l, rfl | rfl | rfl⟩ <;> simp [DealOnly, he] at this
  have hEf : ∀ j, ∀ y ∈ E j, EchoFact s e y := fun j y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .inl rfl
    · rcases mem_toAll hy with rfl | ⟨l, -, -, rfl⟩
      · exact .inr (.inr ⟨_, .inl rfl⟩)
      · exact .inr (.inr ⟨_, .inr (.inl rfl)⟩)
  have hEc : ∀ j, ∀ y ∈ E j, y = .echoed e ∨ y = .got s j (.echo e) ∨ ∃ l, y = .made s l (.echo e) := fun j y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .inl rfl
    · rcases mem_toAll hy with rfl | ⟨l, -, -, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_, rfl⟩)
  obtain ⟨σ0, t0, r0, -, -, l0, -, L0⟩ := read_all (c := c) (p := p) (y := x) s.hd.sequencer e h.inj h.run fun j hj => by
    have hcur : ((x j).logs s.hd.sequencer).isOpen s = true := by
      obtain ⟨sh, hl⟩ := (h.calm j hj).live
      unfold Ctx.live at hl
      split_ifs at hl with hc
      exact hc
    have hnf := hf j hj
    simp only [Proc.lg] at hnf
    simp [Ctx.valid, he, hcur, hnf, hk, hw]
  obtain ⟨σ1, t1, r1, -, -, l1, -, L1⟩ := members_act (c := c) (x := x1) h.inj r0 (fun _ => .echo s (.msg 1))
    (fun j => { facts := E j }) (fun j hj => by
      obtain ⟨sh, hl⟩ := (c1 j hj).live
      have hact : c.act Faults.none (c.auth σ0) (x1 j) (.echo s (.msg 1)) = some { facts := E j } := by
        have hd := hdec j hj []
        rw [addMem_nil] at hd
        simp only [Ctx.act, Ctx.actEcho, hl, Option.bind_some, show Faults.none .echoAgain = false from rfl,
          Bool.false_eq_true, if_false, hd]
        rw [if_pos]
        simp only [he, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          show Faults.none Flag.echoUnapproved = false from rfl, show Faults.none Flag.echoAnyKey = false from rfl,
          Bool.false_eq_true, if_false, hkey, Option.any_some]
        refine ⟨fun z hz => ?_, hok j hj⟩
        have := hm j hj z hz
        cases z <;> simp
        obtain ⟨_, _, _, rfl⟩ := this
        simp [Entry.dec]
      exact hact) (fun _ _ => rfl)
  set x2 := fun j => addMem (E j) (x1 j) with hx2
  have run1 : ∀ j ∈ positions4, σ1.running (p j) = some (x2 j) := r1
  have c2 : ∀ j ∈ positions4, CalmAt c s D j (x2 j) := fun j hj => (c1 j hj).addMem fun z hz => by
    rcases hEc j z hz with rfl | rfl | ⟨l, rfl⟩ <;> simp
  obtain ⟨σ2, s2, G, run2, hgot, hG, -, -, l2, -, L2⟩ := members_deliver (c := c) (σ := σ1) (y := x2) s
    (fun _ _ => .echo e) h.inj run1 (fun j hj => (c2 j hj).live) (fun j hj => (c2 j hj).party)
    (fun j hj => ⟨_, (c2 j hj).life⟩)
    (fun q hq => by
      obtain ⟨hj, hk', hjk⟩ := mem_pairs4.1 hq
      rw [hx2, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (List.mem_cons_of_mem _ (made_mem_toAll (fun _ => Pay.echo e) (hmem ▸ hk') (Ne.symm hjk))))
    (fun q hq => by
      obtain ⟨hj, hk', hjk⟩ := mem_pairs4.1 hq
      simp only [Proc.has, decide_eq_false_iff_not]
      intro hz
      rcases mem_layers hz with hz | hz
      · rcases hEc _ _ hz with e' | e' | ⟨l, e'⟩ <;> cases e'
      · exact hno _ hj _ hz (.inr (.inr ⟨_, .inr (.inr rfl)⟩)))
    (fun q hq => by
      obtain ⟨hj, hk', hjk⟩ := mem_pairs4.1 hq
      exact (c2 _ hj).greeted _ (hmem ▸ hk') (Ne.symm hjk))
    (fun q hq => by
      obtain ⟨hj, hk', hjk⟩ := mem_pairs4.1 hq
      refine frame_addMem_none ?_ fun pay hp => ?_
      · unfold Proc.frame
        rw [List.find?_eq_none]
        intro pay hp hn
        obtain ⟨z, hz, hzp⟩ := List.mem_filterMap.1 hp
        have hd := hm _ hk' z hz
        cases z <;> simp only [reduceCtorEq] at hzp
        split_ifs at hzp
        cases hzp
        simp only [decide_eq_true_eq, he] at hn
        cases pay <;> simp [Pay.name] at hn
        obtain ⟨_, _, _, rfl⟩ := hd
        simp at hn
      · rcases hEc _ _ hp with e' | e' | ⟨l, e'⟩
        · cases e'
        · exact absurd (Fact.got.inj e').2.1 hjk
        · cases e')
    (fun _ _ _ => by intro e'; cases e') (fun _ _ => rfl)
  set x3 := fun j => addMem (G j) (x2 j) with hx3
  have hGc : ∀ j ∈ positions4, ∀ z ∈ G j, ∃ l, z = .got s l (.echo e) ∨ z = .sent s l (.echo e) := fun j hj z hz => by
    rcases hG j hj z hz with ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩
    · exact ⟨l, .inl rfl⟩
    · exact ⟨l, .inr rfl⟩
  have c3 : ∀ j ∈ positions4, CalmAt c s D j (x3 j) := fun j hj => (c2 j hj).addMem fun z hz => by
    obtain ⟨l, rfl | rfl⟩ := hGc j hj z hz <;> simp
  obtain ⟨σ3, s3, run3, -, -, l3, -, L3⟩ := members_act (c := c) (x := x3) h.inj run2 (fun _ => .hold s (.msg 1))
    (fun _ => { facts := [.held e] }) (fun j hj => by
      obtain ⟨sh, hl⟩ := (c3 j hj).live
      have hd : ((x3 j).lg s).decision s (.msg 1) = some e := hdec j hj []
      have h1 : (x3 j).has (.echoed e) = true := by simp [Proc.has, hx3, hx2, addMem, hE]
      have h2 : (x3 j).heldDec s (.msg 1) = none := by
        simp only [Proc.heldDec, List.findSome?_eq_none_iff]
        intro z hz
        rcases mem_layers hz with hz | hz
        · obtain ⟨l, rfl | rfl⟩ := hGc j hj z hz <;> rfl
        rcases mem_layers hz with hz | hz
        · rcases hEc j z hz with rfl | rfl | ⟨l, rfl⟩ <;> rfl
        · have := hm j hj z hz
          cases z <;> first | rfl | skip
          obtain ⟨_, _, _, rfl⟩ := this
          simp [Entry.dec]
      have h3 : ∀ l ∈ positions4, (x3 j).has (.got s l (.echo e)) = true := fun l hl' => by
        simp only [Proc.has, decide_eq_true_eq]
        by_cases e' : l = j
        · subst e'
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _
            (got_mem_toAll (fun _ => Pay.echo e) (hmem ▸ hj))))
        · exact List.mem_append_left _ (hgot (l, j) (mem_pairs4.2 ⟨hl', hj, e'⟩))
      have h5 : s.t = 3 := by rw [Sid.t, hr]; rfl
      simp only [Ctx.act, Ctx.actHold, hl, hd, Option.bind_some, h1, h2, hmem, h5]
      simp [Faults.none, h3 1 (by simp), h3 2 (by simp), h3 3 (by simp), h3 4 (by simp)]) (fun _ _ => rfl)
  have eq4 : ∀ j, addMem [Fact.held e] (x3 j) = addMem ([.held e] ++ (G j ++ E j)) (x1 j) := fun j => by
    simp only [hx3, hx2, addMem_addMem]
  refine ⟨σ3, fun j => [.held e] ++ (G j ++ E j), (t0.trans (t1.trans (s2.trans s3))).mono,
    fun hL => L3 (L2 (L1 (L0 hL) fun j _ y hy => by rcases hEc j y hy with rfl | rfl | ⟨_, rfl⟩ <;> rfl)) (by simp [loud]),
    by rw [l3, l2, l1, l0], ⟨h.four, h.inj, fun j hj => ?_, fun j hj => ?_⟩,
    fun j hj => ⟨fun z hz => ?_, ?_⟩⟩
  · rw [run3 j hj, eq4]
  · have := (c3 j hj).holdMsg m
    rw [← he, eq4] at this
    exact this
  · rcases List.mem_append.1 hz with hz | hz
    · exact .inr (.inl (List.mem_singleton.1 hz))
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨l, rfl | rfl⟩ := hGc j hj z hz
      · exact .inr (.inr ⟨_, .inl rfl⟩)
      · exact .inr (.inr ⟨_, .inr (.inr rfl)⟩)
    · exact hEf j z hz
  · simp [Proc.heldDec, addMem, he, Entry.dec]
end
end JoinRun.Kg
end Gyre.Async
