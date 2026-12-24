import Gyre.Async.Proof.Runs.RunOutFix
import Gyre.Async.Proof.Runs.RunOutShow
import Gyre.Async.Witness.Keygen.RunB
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}
theorem fix_phase {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {pub : Pub ℕ A} {r : ℕ → ℕ} (h : Four4 c σ s D p x)
    (hr : s.committee = r4) (ht : s.hd.target = r4) (hk : s.hd.kind ≠ .sign)
    (hf : ∀ j ∈ positions4, ((x j).lg s).decision s .fix = none) (hm : ∀ j ∈ positions4, ∀ y ∈ (x j).mem, DealOnly y)
    (hau : ∀ j ∈ positions4, c.auth σ (j - 1) (ackOf c s pub j (r j)) = true) :
    ∃ (τ : State ℕ A) (Z : ℕ → List (Fact ℕ A)), Moves c 1000 (fun pid => ∃ j ∈ positions4, pid = p j) σ τ ∧
      Four4 c τ s D p (fun j => addMem (Z j) (readProc (x j) s.hd.sequencer (.fix s (acksOf c s pub r)))) ∧
      ∀ j ∈ positions4, (∀ y ∈ Z j, EchoFact s (.fix s (acksOf c s pub r)) y) ∧
        (addMem (Z j) (readProc (x j) s.hd.sequencer (.fix s (acksOf c s pub r)))).heldDec s .fix =
          some (.fix s (acksOf c s pub r)) := by
  set e : Entry ℕ A := .fix s (acksOf c s pub r) with he
  have hmem : s.members = positions4 := h.four.2.2
  set x1 := fun j => readProc (x j) s.hd.sequencer e with hx1
  set E : ℕ → List (Fact ℕ A) := fun j => .echoed e :: toAll s j fun _ => .echo e with hE
  have c1 : ∀ j ∈ positions4, CalmAt c s D j (x1 j) := fun j hj => (h.calm j hj).readFix _
  have hdec : ∀ j ∈ positions4, ∀ ys, ((addMem ys (x1 j)).lg s).decision s .fix = some e := fun j hj ys => by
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
  obtain ⟨σ1, y, m1, h1⟩ := in_turn (c := c) (n := 2) (p := p) (x := x) (R := fun j y => y = addMem (E j) (x1 j))
    (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial) (σ0 := σ) positions4 σ (by decide) h.inj Relation.ReflTransGen.refl
    h.run (fun j hj τ hs hx => by
      have hcur : ((x j).logs s.hd.sequencer).isOpen s = true := by
        obtain ⟨sh, hl⟩ := (h.calm j hj).live
        unfold Ctx.live at hl
        split_ifs at hl with hc
        exact hc
      have hfix : Ctx.fixOk Faults.none (c.auth τ) s (acksOf c s pub r) = true := by
        have a := fun k hk => hs.auth (hau k hk)
        have a1 := a 1 (by simp); have a2 := a 2 (by simp); have a3 := a 3 (by simp); have a4 := a 4 (by simp)
        simp only [ackOf] at a1 a2 a3 a4
        simp [Ctx.fixOk, Faults.none, hk, acksOf, positionSet, Sid.n', Sid.a', Sid.party', ht, r4, Committee.n, Committee.a,
          Committee.party]
        exact ⟨a1, a2, a3, a4⟩
      have hnf := hf j hj
      simp only [Proc.lg] at hnf
      obtain ⟨τ1, n1, r1⟩ := read_moves (c := c) (w := s.hd.sequencer) (e := e) hx
        (by simp [Ctx.valid, he, hcur, hnf, hfix])
      obtain ⟨sh, hl⟩ := (c1 j hj).live
      have hact : c.act Faults.none (c.auth τ1) (x1 j) (.echo s .fix) = some { facts := E j } := by
        have hd := hdec j hj []
        rw [addMem_nil] at hd
        simp only [Ctx.act, Ctx.actEcho, hl, Option.bind_some, show Faults.none .echoAgain = false from rfl,
          Bool.false_eq_true, if_false, hd]
        rw [if_pos]
        simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
        refine ⟨fun z hz => ?_, rfl⟩
        have := hm j hj z hz
        cases z <;> simp
        obtain ⟨_, _, _, rfl⟩ := this
        simp [Entry.dec]
      obtain ⟨n2, r2⟩ := act_moves r1 hact fun z hz => by
        rcases hEc j z hz with rfl | rfl | ⟨l, rfl⟩
        · exact .inr ⟨_, _, rfl⟩
        · exact .inl rfl
        · exact .inl rfl
      exact ⟨_, _, n1.trans n2, r2, rfl, trivial⟩)
  set x2 := fun j => addMem (E j) (x1 j) with hx2
  have run1 : ∀ j ∈ positions4, σ1.running (p j) = some (x2 j) := fun j hj => by rw [(h1 j hj).1, (h1 j hj).2.1]
  have c2 : ∀ j ∈ positions4, CalmAt c s D j (x2 j) := fun j hj => (c1 j hj).addMem fun z hz => by
    rcases hEc j z hz with rfl | rfl | ⟨l, rfl⟩ <;> simp
  obtain ⟨σ2, s2, G, run2, hgot, hG, oth2, -, -, -, L2⟩ := members_deliver (c := c) (σ := σ1) (y := x2) s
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
  obtain ⟨σ3, s3, run3, oth3, -, -, -, L3⟩ := members_act (c := c) (x := x3) h.inj run2 (fun _ => .hold s .fix)
    (fun _ => { facts := [.held e] }) (fun j hj => by
      obtain ⟨sh, hl⟩ := (c3 j hj).live
      have hd : ((x3 j).lg s).decision s .fix = some e := hdec j hj []
      have h1 : (x3 j).has (.echoed e) = true := by simp [Proc.has, hx3, hx2, addMem, hE]
      have h2 : (x3 j).heldDec s .fix = none := by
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
  have M : Moves c 200 (fun pid => ∃ j ∈ positions4, pid = p j) σ1 σ3 :=
    ⟨s2.trans s3, fun hL => L3 (L2 hL) (by simp [loud]), fun pid _ hn => by
      have hn' : ∀ j ∈ positions4, pid ≠ p j := fun j hj e' => hn ⟨j, hj, e'⟩
      rw [oth3 pid hn', oth2 pid hn']⟩
  have eq4 : ∀ j, addMem [Fact.held e] (x3 j) = addMem ([.held e] ++ (G j ++ E j)) (x1 j) := fun j => by
    simp only [hx3, hx2, addMem_addMem]
  refine ⟨σ3, fun j => [.held e] ++ (G j ++ E j), (m1.trans M).le (by decide), ⟨h.four, h.inj, fun j hj => ?_, fun j hj => ?_⟩,
    fun j hj => ⟨fun z hz => ?_, ?_⟩⟩
  · rw [run3 j hj, eq4]
  · have := (c3 j hj).holdFix (acksOf c s pub r)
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
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}
theorem open_after_fix {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {acks : Acks A} {st : Step}
    {vals : List (Step × List A)} (h : Four4 c σ s D p x) (hN : 4 ≤ c.I.N) (hst : st ∈ [Step.coms, .rho, .pub])
    (hx : ∀ j ∈ positions4, Fixed s acks (x j)) (hf : ∀ j ∈ positions4, Fresh (x j) s st)
    (hv : ∀ j ∈ positions4, (x j).openedAll s (c.circ.reads s (shape1 c s D) st) = some vals)
    (hs : st ∈ c.steps s (shape1 c s D)) (hr : c.circ.runs s (shape1 c s D) vals st = true)
    (hne : trueVals c s ⟨[D], [], some acks, vals⟩ st 0 ≠ []) :
    ∃ (τ : State ℕ A) (y : ℕ → Proc ℕ A), Moves c 1000 (fun pid => ∃ j ∈ positions4, pid = p j) σ τ ∧ Four4 c τ s D p y ∧ (∃ pub, Fact.used s st 1 pub ∈ (y 1).mem ∧ pub.deals = [D]) ∧
      ∀ j ∈ positions4, Fixed s acks (y j) ∧
        (y j).openedAt s st = some (padded s.f (trueVals c s ⟨[D], [], some acks, vals⟩ st 0)) ∧
        ∀ st', st' ≠ st → (y j).openedAt s st' = (x j).openedAt s st' ∧ (Fresh (x j) s st' → Fresh (y j) s st') := by
  have h3 : st.attemptNo = none ∧ st.needs = some .fix ∧ c.mode s (shape1 c s D) st = .opn ∧ st ≠ .give := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
    rcases hst with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, by simp⟩
  obtain ⟨τ, s1, L, Y, hrun, hin, hu, hY, hoth, -, -, hus, -⟩ := open_step_full (pub := ⟨[D], [], some acks, vals⟩) h hN hf
    (fun j hj => gate_calm (h.calm j hj) h3.1 (hv j hj) (.inr ⟨h3.2.1, acks, rfl, (hx j hj).held⟩) (.inl hs) hr)
    rfl h3.2.2.1 h3.2.2.2 hne
  refine ⟨τ, fun j => addMem (Y j) (x j), ⟨s1, L, fun pid _ hn => hoth pid fun j hj e => hn ⟨j, hj, e⟩⟩,
    ⟨h.four, h.inj, hrun, fun j hj => (h.calm j hj).addMem fun z hz => calm_of_step (hY j hj z hz).1⟩,
    ⟨_, List.mem_append_left _ (hus 1 (by simp)), rfl⟩, fun j hj => ⟨⟨?_, fun q b hz => ?_⟩, openedAt_front (hin j hj) (hu j hj), fun st' hne' => ⟨?_, fun hF => ?_⟩⟩⟩
  · rw [heldDec_addMem fun e hz => by simpa [stepOfFact] using (hY j hj _ hz).1]
    exact (hx j hj).held
  · rcases mem_layers hz with hz | hz
    · simpa [stepOfFact] using (hY j hj _ hz).1
    · exact (hx j hj).noObj q b hz
  · exact openedAt_addMem fun xs hz => hne' (by simpa [stepOfFact] using (hY j hj _ hz).1)
  · exact hF.addMem fun z hz => by rw [(hY j hj z hz).1]; simpa using Ne.symm hne'
theorem show_phase {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {acks : Acks A} {cs rho pb : List A}
    (h : Four4 c σ s D p x) (hr : s.committee = r4) (hx : ∀ j ∈ positions4, Fixed s acks (x j))
    (ho : ∀ j ∈ positions4, Ctx.reshareOpened (x j) s = some (cs, rho, pb)) :
    ∃ τ, Moves c 4 (fun pid => ∃ j ∈ positions4, pid = p j) σ τ ∧
      ∀ j ∈ positions4, c.auth τ (j - 1) (.out (c.mkOut Faults.none s acks cs rho pb)) = true := by
  set b : Signed ℕ A := .out (c.mkOut Faults.none s acks cs rho pb) with hb
  obtain ⟨τ, y, m, h1⟩ := in_turn (c := c) (n := 1) (p := p) (x := x) (R := fun _ _ => True)
    (Q := fun j τ => c.auth τ (j - 1) b = true) (fun _ _ _ hs hq => hs.auth hq) (σ0 := σ) positions4 σ (by decide) h.inj
    Relation.ReflTransGen.refl h.run (fun j hj τ _ hrun => by
      have hparty : (x j).party = j - 1 := by
        have e := (h.calm j hj).party
        rw [Sid.party, hr] at e
        simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> exact (Option.some.inj e).symm
      obtain ⟨sh, hl⟩ := (h.calm j hj).live
      have hact : c.act Faults.none (c.auth τ) (x j) (.out (.endorse s)) =
          some { facts := [.obj (x j).party b], sigs := [b], posts := toParties s s.members (.obj (x j).party b) } := by
        have hn : (x j).has (.obj (x j).party b) = false := by simpa [Proc.has] using (hx j hj).noObj _ _
        have hg : Ctx.gateFix Faults.none (x j) .noFixGate s = some acks := by
          simp [Ctx.gateFix, Ctx.gateDec, Faults.none, (hx j hj).held]
        simp only [Ctx.act, Ctx.actOut, Ctx.actEndorse, hl, hg, Option.bind_some,
          show Faults.none .endorseEarly = false from rfl, Bool.false_eq_true, if_false, ho j hj, Ctx.signObj, ← hb, hn]
      obtain ⟨m, r⟩ := act_moves hrun hact (by simp [Soft, loud])
      exact ⟨_, _, m, r, trivial, by simp [Ctx.auth, State.add, hparty]⟩)
  exact ⟨τ, m, fun j hj => (h1 j hj).2.2⟩
theorem out_phase {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {vals : List (Step × List A)}
    (h : Four4 c σ s D p x) (hr : s.committee = r4) (ht : s.hd.target = r4) (hok : c.committeeOk r4 = true)
    (hcor : ∀ q < 4, c.cor q = false) (hopen : Ctx.openOk Faults.none s = true)
    (hx : ∀ j ∈ positions4, Ripe c s D vals (x j)) (hc : OutOk c s D vals) :
    ∃ τ o, Moves c 10000 (fun pid => ∃ j ∈ positions4, pid = p j) σ τ ∧
      Shown c τ s (if s.fromBlank then some (c.keyOn s.f fun k => trueW c s D (.key k)) else none)
        (shareOf c s D vals) o ∧ (s.fromBlank = true → ∃ pub, Has0 τ (.used s .pub 1 pub) ∧ pub.deals = [D]) := by
  have hN : 4 ≤ c.I.N := by
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have : 2 * 4 ≤ c.I.N := hok.1.2
    omega
  have hhand : s.fromBlank = true → s.hd.kind = .reshare := fun e => by
    simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at e
    exact e.1
  have hk : s.hd.kind ≠ .sign := by
    rcases hc.kind with e | e
    · rw [e]; simp
    · rw [hhand e]; simp
  have hposns : s.positions' = positions4 := by rw [Sid.positions', Sid.n', ht]; rfl
  obtain ⟨σ1, Y, r, m1, h1⟩ := give_phase h hr ht hok hcor hopen hk hc.give (fun j hj => (hx j hj).took)
    (fun j hj => (hx j hj).noFix) hc.binary
  have F1 : Four4 c σ1 s D p fun j => addMem (Y j) (x j) := ⟨h.four, h.inj, fun j hj => (h1 j hj).1, fun j hj =>
    (h.calm j hj).addMem fun y hy => by rcases (h1 j hj).2.1 y hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp⟩
  obtain ⟨σ2, Z, m2, F2, h2⟩ := fix_phase (pub := givePub D vals) (r := r) F1 hr ht hk (fun j hj => (hx j hj).noFix)
    (fun j hj y hy => by
      rcases mem_layers hy with hy | hy
      · rcases (h1 j hj).2.1 y hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
      · exact (hx j hj).mem y hy) fun j hj => (h1 j hj).2.2
  set acks := acksOf c s (givePub D vals) r with hacks
  set x2 := fun j => addMem (Z j) (readProc (addMem (Y j) (x j)) s.hd.sequencer (.fix s acks)) with hx2
  have X2 : ∀ j ∈ positions4, Fixed s acks (x2 j) := fun j hj => ⟨(h2 j hj).2, fun q b hz => by
    rcases mem_layers hz with hz | hz
    · rcases (h2 j hj).1 _ hz with e | e | ⟨_, e | e | e⟩ <;> cases e
    rcases List.mem_append.1 hz with hz | hz
    · rcases (h1 j hj).2.1 _ hz with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
    · exact (hx j hj).mem _ hz⟩
  have O2 : ∀ j ∈ positions4, ∀ st, (x2 j).openedAt s st = (x j).openedAt s st := fun j hj st => by
    rw [hx2, openedAt_addMem fun xs hz => by rcases (h2 j hj).1 _ hz with e | e | ⟨_, e | e | e⟩ <;> cases e]
    exact openedAt_addMem (x := x j) fun xs hz => by rcases (h1 j hj).2.1 _ hz with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
  have R2 : ∀ j ∈ positions4, ∀ st ∈ [Step.coms, .rho, .pub], Fresh (x2 j) s st := fun j hj st hst z hz => by
    rcases mem_layers hz with hz | hz
    · rcases (h2 j hj).1 _ hz with rfl | rfl | ⟨_, rfl | rfl | rfl⟩ <;> simp [stepOfFact, Pay.name]
    rcases List.mem_append.1 hz with hz | hz
    · rcases (h1 j hj).2.1 _ hz with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [stepOfFact, ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]
        rintro rfl
        simp at hst
      · simp [stepOfFact]
    · exact (hx j hj).fresh st hst z hz
  have keep : ∀ {y : Proc ℕ A} {j : ℕ}, j ∈ positions4 → (∀ k, y.openedAt s (.pre k) = (x j).openedAt s (.pre k)) →
      y.openedAll s (c.circ.reads s (shape1 c s D) .give) = some vals := fun {y j} hj hy => by
    rw [← (hx j hj).took]
    exact openedAll_congr fun st hst => by obtain ⟨k, rfl⟩ := hc.pre st hst; exact hy k
  have hcv : trueVals c s ⟨[D], [], some acks, vals⟩ .coms 0 =
      c.comsVals Faults.none s (shape1 c s D) vals acks (trueW c s D) := rfl
  have hch : 0 < s.chunks' := by unfold Sid.chunks'; split_ifs <;> omega
  obtain ⟨σ3, x3, m3, F3, -, h3⟩ := open_after_fix (acks := acks) (st := .coms) (vals := vals) F2 hN (by simp) X2
    (fun j hj => R2 j hj _ (by simp)) (fun j hj => by rw [hc.comsReads]; exact keep hj fun k => O2 j hj _)
    (by
      rcases hc.kind with e | e
      · simp [Ctx.steps, e]
      · simp [Ctx.steps, hhand e, e]) hc.coms
    (by
      rw [hcv, Output.comsVals_none]
      intro e
      have := Output.coms_length c (s := s) (η := shape1 c s D) (vals := vals) (x := trueW c s D)
      rw [(List.append_eq_nil_iff.1 e).1, hposns] at this
      simp at this
      omega)
  rw [hcv] at h3
  set cs := padded s.f (c.comsVals Faults.none s (shape1 c s D) vals acks (trueW c s D)) with hcs
  have fin : ∀ τ rho pb key, c.newKey Faults.none s rho pb = key → key.isSome = s.fromBlank →
      (∀ j ∈ positions4, c.auth τ (j - 1) (.out (c.mkOut Faults.none s acks cs rho pb)) = true) →
      Shown c τ s key (shareOf c s D vals) (c.mkOut Faults.none s acks cs rho pb) := by
    intro τ rho pb key hkey hsome hau
    refine ⟨rfl, ht, hkey, fun q hq => hau (q + 1) (by simp; omega), fun j hj => ?_, fun j hj => ?_⟩
    · have hl : acks.lookup j = some (r j, c.encryptShare (j - 1) s j (r j) (shareOf c s D vals j)) := by
        simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> rfl
      rw [Ctx.readShare, Output.mkOut_slot c hcs (hposns ▸ hj), hl]
      exact congrArg some (Output.decrypt_encrypt c _ _ _ _ _)
    · simp only [Ctx.sharePass, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨⟨?_, .inr (hc.binary j hj)⟩, Output.mkOut_com c hcs (hposns ▸ hj)⟩
      rw [shareOf, Output.newShare_length]
      show s.chunks' = if (c.newKey Faults.none s rho pb).isSome then 1 else 3
      rw [hkey, hsome, Sid.chunks']
      rcases hc.kind with e | e
      · simp [Sid.fromBlank, e]
      · simp [hhand e, e]
  by_cases hb : s.fromBlank = true
  · have O3 : ∀ j ∈ positions4, ∀ k, (x3 j).openedAt s (.pre k) = (x j).openedAt s (.pre k) := fun j hj k => by
      rw [((h3 j hj).2.2 _ (by simp)).1, O2 j hj]
    have hrv : trueVals c s ⟨[D], [], some acks, vals⟩ .rho 0 = c.omegaOn fun k => trueW c s D (.key k) := rfl
    obtain ⟨σ4, x4, m4, F4, -, h4⟩ := open_after_fix (acks := acks) (st := .rho) (vals := vals) F3 hN (by simp)
      (fun j hj => (h3 j hj).1) (fun j hj => ((h3 j hj).2.2 _ (by simp)).2 (R2 j hj _ (by simp)))
      (fun j hj => by rw [hc.rhoReads hb]; exact keep hj (O3 j hj)) (by simp [Ctx.steps, hhand hb, hb]) (hc.rho hb)
      (by rw [hrv]; simpa [Ctx.omegaOn] using hc.omega hb)
    rw [hrv] at h4
    have hlk : valsAt (vals ++ [(.rho, rhoVals c s D)]) .rho = rhoVals c s D := by
      have hn : vals.lookup .rho = none := by
        rw [List.lookup_eq_none_iff]
        intro y hy
        have hm : y.1 ∈ vals.map (·.1) := List.mem_map_of_mem hy
        rw [openedAll_keys (hx 1 (by simp)).took] at hm
        obtain ⟨k, e⟩ := hc.pre _ hm
        rw [e]; simp
      simp [valsAt, List.lookup_append, hn]
    have hpv : trueVals c s ⟨[D], [], some acks, vals ++ [(.rho, rhoVals c s D)]⟩ .pub 0 =
        c.teeOn (rhoVals c s D) fun k => trueW c s D (.key k) := by
      show c.teeOn (valsAt (vals ++ [(.rho, rhoVals c s D)]) .rho) _ = _
      rw [hlk]; rfl
    obtain ⟨σ5, x5, m5, F5, u5, h5⟩ := open_after_fix (acks := acks) (st := .pub)
      (vals := vals ++ [(.rho, rhoVals c s D)]) F4 hN (by simp) (fun j hj => (h4 j hj).1)
      (fun j hj => ((h4 j hj).2.2 _ (by simp)).2 (((h3 j hj).2.2 _ (by simp)).2 (R2 j hj _ (by simp))))
      (fun j hj => by
        rw [hc.pubReads hb]
        exact openedAll_snoc (keep hj fun k => by rw [((h4 j hj).2.2 _ (by simp)).1, O3 j hj]) (h4 j hj).2.1)
      (by simp [Ctx.steps, hhand hb, hb]) (hc.pub hb) (by rw [hpv]; simpa [Ctx.teeOn] using hc.tee hb)
    rw [hpv] at h5
    obtain ⟨τ, m6, hau⟩ := show_phase (cs := cs) (rho := rhoVals c s D) (pb := pubVals c s D) F5 hr
      (fun j hj => (h5 j hj).1) fun j hj => by
        have e1 : (x5 j).openedAt s .coms = some cs := by
          rw [((h5 j hj).2.2 _ (by simp)).1, ((h4 j hj).2.2 _ (by simp)).1, (h3 j hj).2.1]
        have e2 : (x5 j).openedAt s .rho = some (rhoVals c s D) := by
          rw [((h5 j hj).2.2 _ (by simp)).1, (h4 j hj).2.1]; rfl
        have e3 : (x5 j).openedAt s .pub = some (pubVals c s D) := (h5 j hj).2.1
        simp [Ctx.reshareOpened, e1, e2, e3, hb]
    refine ⟨τ, _, (((((m1.trans m2).trans m3).trans m4).trans m5).trans m6).le, fin τ _ _ _ ?_ (by simp [hb]) hau, fun _ => u5.imp fun pub hu =>
      ⟨Has0.after m6.steps ⟨_, List.mem_of_getElem? (Basic.running_some.1 (F5.run 1 (by simp))).1, by
        have := (F5.calm 1 (by simp)).party
        rw [Sid.party, hr] at this
        exact (Option.some.inj this).symm, hu.1⟩, hu.2⟩⟩
    simp only [Ctx.newKey, hb, if_true, show Faults.none .rhoNotAlone = false from rfl, Bool.false_eq_true, if_false]
    rfl
  · have hg : s.hd.kind = .keygen := hc.kind.resolve_right hb
    have hsrc : s.src = [] := by
      simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hopen
      exact hopen.1.1.1.1.1 hg
    obtain ⟨τ, m6, hau⟩ := show_phase (cs := cs) (rho := []) (pb := []) F3 hr (fun j hj => (h3 j hj).1) fun j hj => by
      simp [Ctx.reshareOpened, (h3 j hj).2.1, hb]
    refine ⟨τ, _, (((m1.trans m2).trans m3).trans m6).le, fin τ _ _ _ ?_ (by simp [hb]) hau, fun e => absurd e hb⟩
    simp [Ctx.newKey, hb, Faults.none, Sid.key, Sid.out, hsrc]
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem Steps.had {σ τ : State ℕ A} (h : Steps c Faults.none σ τ) {y : Fact ℕ A} (hy : σ.Had y) : τ.Had y := by
  induction h with
  | refl => exact hy
  | tail _ h2 ih => exact h2.elim fun _ h2 => Basic.had_step h2.2 ih
end
end JoinRun.Kg
end Gyre.Async
