import Gyre.Async.Proof.Model.OutputGive
import Gyre.Async.Proof.Runs.RunOpen
import Gyre.Async.Proof.Runs.RunOutBase
import Gyre.Async.Proof.Runs.RunOutGive
import Gyre.Async.Witness.Keygen.RunA
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ : State ℕ A} {s : Sid ℕ A} {D : Stmts ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}
theorem open_step_full {pub : Pub ℕ A} {st : Step} (h : Four4 c σ s D p x) (hN : 4 ≤ c.I.N)
    (hf : ∀ j ∈ positions4, Fresh (x j) s st) (hg : ∀ j ∈ positions4, c.gate Faults.none (x j) s st 1 = some pub)
    (hp : pub.deals = [D]) (hm : c.modeOn Faults.none s pub st = .opn) (hst : st ≠ .give)
    (hne : trueVals c s pub st 0 ≠ []) :
    ∃ σ', Upto c Faults.none 1000 σ σ' ∧ (c.NoLuck σ → c.NoLuck σ') ∧ ∃ Y : ℕ → List (Fact ℕ A),
      (∀ j ∈ positions4, σ'.running (p j) = some (addMem (Y j) (x j))) ∧
      (∀ j ∈ positions4, Fact.opened s st (padded s.f (trueVals c s pub st 0)) ∈ Y j) ∧
      (∀ j ∈ positions4, ∀ xs, Fact.opened s st xs ∈ Y j → xs = padded s.f (trueVals c s pub st 0)) ∧
      (∀ j ∈ positions4, StepFacts s st (Y j)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ (∀ j ∈ positions4, Fact.used s st 1 pub ∈ Y j) ∧
      Fact.got s 1 (.toKing st (kingVec s.f (trueVals c s pub st 1) 2)) ∈ Y 2 ∧
      Fact.got s 1 (.fromKing st 1 (kingVec s.f (trueVals c s pub st 0) 1)) ∈ Y 2 := by
  obtain ⟨h4, hinj, hrun, hcalm⟩ := h
  have hmem4 : s.members = positions4 := h4.2.2
  obtain ⟨σ1, s1, hrun1, hoth1, hsig1, hlen1, -, hL1⟩ := members_act (c := c) hinj hrun
    (fun _ => .arith (.toKings s st)) (toKingsRes c s pub st)
    (fun j hj => act_toKings (hcalm j hj) (hf j hj) (hg j hj) hp hm hst hne _) (fun _ _ => rfl)
  set V := fun j => trueVals c s pub st j with hV
  have hlive0 : ∀ j ∈ positions4, ∃ sh, c.live (x j) s = some (j, sh) := fun j hj => (hcalm j hj).live
  have hnj : ∀ {ys : List (Fact ℕ A)}, StepFacts s st ys → ∀ z ∈ ys, ∀ s' j' sh, z ≠ .joined s' j' sh :=
    fun hy z hz => (calm_of_step (hy z hz).1).1
  have hfresh_got : ∀ j ∈ positions4, ∀ h pay', Fact.got s h pay' ∈ (x j).mem → pay'.name.2.1 = some st → False := by
    intro j hj h pay' hm' hn'
    exact hf j hj _ hm' (by simp [stepOfFact, hn'])
  set y1 := fun j => addMem (toKingsRes c s pub st j).facts (x j) with hy1
  obtain ⟨σ2, s2, G2, hrun2, hmem2, hchar2, hoth2, hsig2, hlen2, -, hL2⟩ := members_deliver (c := c) (σ := σ1) (y := y1)
    s (fun j k => .toKing st (kingVec s.f (V j) k)) hinj hrun1
    (fun j hj => by rw [hy1, live_addMem (hnj (toKingsRes_facts c s pub st j))]; exact hlive0 j hj)
    (fun j hj => (hcalm j hj).party)
    (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy1, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (List.mem_cons_of_mem _ (made_mem_toAll (fun k => Pay.toKing st (kingVec s.f (V q.1) k)) (hmem4 ▸ hk)
        (Ne.symm hjk))))
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy1, has_addMem, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨fun hm' => ?_, ?_⟩
      · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hm'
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
      simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hp'
      rcases mem_toAll hp' with e | ⟨l, -, -, e⟩
      · exact absurd (Fact.got.inj e).2.1 hjk
      · cases e)
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG2 : ∀ k ∈ positions4, StepFacts s st (G2 k) := fun k hk =>
    stepFacts_round (pay := fun j k => Pay.toKing st (kingVec s.f (V j) k)) (fun _ _ => rfl) (hchar2 k hk)
  set y2 := fun k => addMem (G2 k) (y1 k) with hy2
  have hlive2 : ∀ k ∈ positions4, ∃ sh, c.live (y2 k) s = some (k, sh) := fun k hk => by
    rw [hy2, live_addMem (hnj (hG2 k hk)), hy1, live_addMem (hnj (toKingsRes_facts c s pub st k))]
    exact hlive0 k hk
  have hused2 : ∀ k ∈ positions4, (y2 k).usedStep s st 1 = true := fun k hk => by
    simp only [Proc.usedStep, List.any_eq_true]
    refine ⟨.used s st 1 pub, ?_, by simp⟩
    simp [hy2, hy1, addMem, toKingsRes]
  have hvec2 : ∀ k ∈ positions4, ∀ h ∈ [1, 2, 3], (y2 k).vecOf s h (10, some st, 1, 0) =
      some (kingVec s.f (V h) k) := by
    intro k hk h hh
    have hh4 : h ∈ positions4 := by simp at hh ⊢; omega
    have hfr : (y2 k).frame s h (Pay.toKing (P := ℕ) st (kingVec s.f (V h) k)).name =
        some (.toKing st (kingVec s.f (V h) k)) := by
      refine frame_of_unique ?_ fun pay' hp' hn' => ?_
      · by_cases e : h = k
        · subst e
          simp only [hy2, hy1, addMem, List.mem_append]
          exact .inr (.inl (List.mem_cons_of_mem _ (got_mem_toAll (fun k' => Pay.toKing st (kingVec s.f (V h) k'))
            (hmem4 ▸ hk))))
        · simp only [hy2, addMem, List.mem_append]
          exact .inl (hmem2 (h, k) (mem_pairs4.2 ⟨hh4, hk, e⟩))
      · rcases mem_layers hp' with hz | hz
        · rcases hchar2 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        · rcases mem_layers hz with hz | hz
          · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hz
            rcases mem_toAll hz with e | ⟨l, -, -, e⟩
            · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
            · cases e
          · exact (hfresh_got k hk h pay' hz (by rw [hn']; rfl)).elim
    exact vecOf_of_frame hfr (.inl rfl)
  have hking2 : ∀ k ∈ positions4, (y2 k).has (.king s st 1) = false := fun k hk => by
    simp only [Proc.has, decide_eq_false_iff_not]
    intro hz
    rcases mem_layers hz with hz | hz
    · rcases hchar2 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases mem_layers hz with hz | hz
      · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hz
        rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
      · exact hf k hk _ hz rfl
  obtain ⟨σ3, s3, hrun3, hoth3, hsig3, hlen3, -, hL3⟩ := members_act (c := c) (x := y2) hinj
    (fun k hk => by rw [hrun2 k hk]) (fun k => .arith (.king s st [1, 2, 3] (kingVec s.f (V 0) k).length))
    (kingRes c s pub st)
    (fun k hk => act_king h4 hN (hlive2 k hk) (hused2 k hk) (hking2 k hk) hm (hvec2 k hk) _) (fun _ _ => rfl)
  set y3 := fun k => addMem (kingRes c s pub st k).facts (y2 k) with hy3
  have hlive3 : ∀ k ∈ positions4, ∃ sh, c.live (y3 k) s = some (k, sh) := fun k hk => by
    rw [hy3, live_addMem (hnj (kingRes_facts c s pub st k))]; exact hlive2 k hk
  obtain ⟨σ4, s4, G4, hrun4, hmem4', hchar4, hoth4, hsig4, hlen4, -, hL4⟩ := members_deliver (c := c) (σ := σ3) (y := y3)
    s (fun j _ => .fromKing st 1 (kingVec s.f (V 0) j)) hinj hrun3 hlive3
    (fun j hj => (hcalm j hj).party)
    (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy3, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (List.mem_cons_of_mem _ (made_mem_toAll (fun _ => Pay.fromKing st 1 (kingVec s.f (V 0) q.1))
        (hmem4 ▸ hk) (Ne.symm hjk))))
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      simp only [Proc.has, decide_eq_false_iff_not]
      intro hz
      rcases mem_layers hz with hz | hz
      · simp only [kingRes, List.mem_cons, reduceCtorEq, false_or] at hz
        rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
      rcases mem_layers hz with hz | hz
      · rcases hchar2 q.1 hj _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩ <;> cases e
      rcases mem_layers hz with hz | hz
      · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hz
        rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
      · exact hf q.1 hj _ hz rfl)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy3, frames_addMem, hy2, frames_addMem, hy1, frames_addMem]
      intro e
      simp only [List.append_eq_nil_iff] at e
      exact (hcalm q.1 hj).greeted q.2 (hmem4 ▸ hk) (Ne.symm hjk) e.2.2.2)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      refine frame_addMem_none (frame_addMem_none (frame_addMem_none ((hf q.2 hk).frame_none rfl) ?_) ?_) ?_
      · intro pay' hp'
        simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hp'
        rcases mem_toAll hp' with e | ⟨l, -, -, e⟩
        · exact absurd (Fact.got.inj e).2.1 hjk
        · cases e
      · intro pay' hp'
        rcases hchar2 q.2 hk _ hp' with ⟨j, -, e⟩ | ⟨l, -, e⟩
        · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; intro hn; cases hn
        · cases e
      · intro pay' hp'
        simp only [kingRes, List.mem_cons, reduceCtorEq, false_or] at hp'
        rcases mem_toAll hp' with e | ⟨l, -, -, e⟩
        · exact absurd (Fact.got.inj e).2.1 hjk
        · cases e)
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG4 : ∀ k ∈ positions4, StepFacts s st (G4 k) := fun k hk =>
    stepFacts_round (pay := fun j _ => Pay.fromKing st 1 (kingVec s.f (V 0) j)) (fun _ _ => rfl) (hchar4 k hk)
  set y4 := fun k => addMem (G4 k) (y3 k) with hy4
  have hlive4 : ∀ k ∈ positions4, ∃ sh, c.live (y4 k) s = some (k, sh) := fun k hk => by
    rw [hy4, live_addMem (hnj (hG4 k hk))]; exact hlive3 k hk
  have hused4 : ∀ k ∈ positions4, (y4 k).usedStep s st 1 = true := fun k hk => by
    simp only [Proc.usedStep, List.any_eq_true]
    refine ⟨.used s st 1 pub, ?_, by simp⟩
    simp [hy4, hy3, hy2, hy1, addMem, toKingsRes]
  have hopen4 : ∀ k ∈ positions4, (y4 k).openedAt s st = none := fun k hk => by
    simp only [Proc.openedAt, List.findSome?_eq_none_iff]
    intro z hz
    cases z with
    | opened s' st' xs =>
      simp only
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        exfalso
        rcases mem_layers hz with hz | hz
        · rcases hchar4 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩ <;> cases e
        rcases mem_layers hz with hz | hz
        · simp only [kingRes, List.mem_cons, reduceCtorEq, false_or] at hz
          rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
        rcases mem_layers hz with hz | hz
        · rcases hchar2 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩ <;> cases e
        rcases mem_layers hz with hz | hz
        · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hz
          rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
        · exact hf k hk _ hz rfl
      · rfl
    | _ => rfl
  have hvec4 : ∀ j ∈ positions4, ∀ k ∈ [1, 2, 3], (y4 j).vecOf s k (11, some st, 1, 0) =
      some (kingVec s.f (V 0) k) := by
    intro j hj k hk
    have hk4 : k ∈ positions4 := by simp at hk ⊢; omega
    have hfr : (y4 j).frame s k (Pay.fromKing (P := ℕ) st 1 (kingVec s.f (V 0) k)).name =
        some (.fromKing st 1 (kingVec s.f (V 0) k)) := by
      refine frame_of_unique ?_ fun pay' hp' hn' => ?_
      · by_cases e : k = j
        · subst e
          simp only [hy4, hy3, addMem, List.mem_append]
          exact .inr (.inl (List.mem_cons_of_mem _ (got_mem_toAll (fun _ => Pay.fromKing st 1 (kingVec s.f (V 0) k))
            (hmem4 ▸ hj))))
        · simp only [hy4, addMem, List.mem_append]
          exact .inl (hmem4' (k, j) (mem_pairs4.2 ⟨hk4, hj, e⟩))
      · rcases mem_layers hp' with hz | hz
        · rcases hchar4 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        rcases mem_layers hz with hz | hz
        · simp only [kingRes, List.mem_cons, reduceCtorEq, false_or] at hz
          rcases mem_toAll hz with e | ⟨l, -, -, e⟩
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        rcases mem_layers hz with hz | hz
        · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
          · cases e
        rcases mem_layers hz with hz | hz
        · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hz
          rcases mem_toAll hz with e | ⟨l, -, -, e⟩
          · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
          · cases e
        · exact (hfresh_got j hj k pay' hz (by rw [hn']; rfl)).elim
    exact vecOf_of_frame hfr (.inr ⟨st, 1, rfl⟩)
  obtain ⟨σ5, s5, hrun5, hoth5, hsig5, hlen5, -, hL5⟩ := members_act (c := c) (x := y4) hinj
    (fun k hk => by rw [hrun4 k hk]) (fun _ => .arith (.opened s st [1, 2, 3] (colsOf s.f (V 0))))
    (fun _ => { facts := [.opened s st (padded s.f (V 0))] })
    (fun j hj => act_opened h4 (hlive4 j hj) (hused4 j hj) (hopen4 j hj) (hvec4 j hj) _) (fun _ _ => rfl)
  have hT : ∀ j ∈ positions4, StepFacts s st (toKingsRes c s pub st j).facts := fun j _ => toKingsRes_facts c s pub st j
  have hK : ∀ j ∈ positions4, StepFacts s st (kingRes c s pub st j).facts := fun j _ => kingRes_facts c s pub st j
  have hO : StepFacts s st [Fact.opened s st (padded s.f (V 0))] := fun z hz => by
    simp at hz; subst hz; simp [stepOfFact, loud]
  refine ⟨σ5, (s1.trans (s2.trans (s3.trans (s4.trans s5)))).mono, fun hL => ?_,
    fun j => [.opened s st (padded s.f (V 0))] ++ G4 j ++ (kingRes c s pub st j).facts ++ G2 j ++
      (toKingsRes c s pub st j).facts, fun j hj => ?_, fun j hj => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))), fun j hj xs hxs => ?_,
    fun j hj => ?_, fun pid hpid => ?_, ?_, ?_, fun j _ => List.mem_append_right _ List.mem_cons_self,
    List.mem_append_left _ (List.mem_append_right _ (hmem2 (1, 2) (by decide))),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (hmem4' (1, 2) (by decide)))))⟩
  · exact hL5 (hL4 (hL3 (hL2 (hL1 hL fun j hj y hy => (hT j hj y hy).2)) fun j hj y hy => (hK j hj y hy).2))
      fun j hj y hy => (hO y hy).2
  · rw [hrun5 j hj]
    simp only [hy4, hy3, hy2, hy1, addMem_addMem, List.append_assoc]
  · simp only [List.mem_append] at hxs
    rcases hxs with (((hz | hz) | hz) | hz) | hz
    · simpa using hz
    · rcases hchar4 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · simp only [kingRes, List.mem_cons, reduceCtorEq, false_or] at hz
      rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
    · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · simp only [toKingsRes, List.mem_cons, reduceCtorEq, false_or] at hz
      rcases mem_toAll hz with e | ⟨l, -, -, e⟩ <;> cases e
  · exact (((hO.append (hG4 j hj)).append (hK j hj)).append (hG2 j hj)).append (hT j hj)
  · rw [hoth5 pid hpid, hoth4 pid hpid, hoth3 pid hpid, hoth2 pid hpid, hoth1 pid hpid]
  · rw [hsig5, hsig4, hsig3, hsig2, hsig1]
  · rw [hlen5, hlen4, hlen3, hlen2, hlen1]
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem Steps.keeps {σ τ : State ℕ A} (h : Steps c Faults.none σ τ) :
    (∀ y ∈ σ.sigs, y ∈ τ.sigs) ∧ σ.net <+: τ.net ∧ σ.procs.length ≤ τ.procs.length := by
  induction h with
  | refl => exact ⟨fun _ hy => hy, List.prefix_refl _, le_rfl⟩
  | tail _ h2 ih =>
    obtain ⟨a, -, h2⟩ := h2
    have k := step_keeps h2
    exact ⟨fun y hy => k.1 y (ih.1 y hy), ih.2.1.trans k.2.1, ih.2.2.trans k.2.2⟩
theorem Steps.auth {σ τ : State ℕ A} (h : Steps c Faults.none σ τ) {q : ℕ} {b : Signed ℕ A}
    (ha : c.auth σ q b = true) : c.auth τ q b = true := by
  simp only [Ctx.auth, Bool.or_eq_true, List.any_eq_true] at ha ⊢
  exact ha.imp id fun ⟨y, hy, e⟩ => ⟨y, h.keeps.1 y hy, e⟩
theorem Steps.inNet {σ τ : State ℕ A} (h : Steps c Faults.none σ τ) {p q : ℕ} {m : Msg ℕ A} (hm : InNet σ p q m) :
    InNet τ p q m := by
  obtain ⟨idx, pid, e⟩ := hm
  obtain ⟨t, ht⟩ := h.keeps.2.1
  exact ⟨idx, pid, by rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]⟩
structure Moves (c : Ctx K A ℕ) (n : ℕ) (mine : ℕ → Prop) (σ τ : State ℕ A) : Prop where
  upto : Upto c Faults.none n σ τ
  luck : c.NoLuck σ → c.NoLuck τ
  other : ∀ pid, pid < σ.procs.length → ¬ mine pid → τ.running pid = σ.running pid
variable {n m : ℕ}
theorem Moves.steps {mine : ℕ → Prop} {σ τ : State ℕ A} (h : Moves c n mine σ τ) : Steps c Faults.none σ τ := h.upto.steps
theorem Moves.le {mine : ℕ → Prop} {σ τ : State ℕ A} (h : Moves c n mine σ τ) (l : n ≤ m := by first | omega | decide | simp) :
    Moves c m mine σ τ := ⟨h.upto.mono l, h.luck, h.other⟩
theorem Moves.refl (mine : ℕ → Prop) (σ : State ℕ A) : Moves c n mine σ σ :=
  ⟨.refl .., id, fun _ _ _ => rfl⟩
theorem Moves.trans {mine : ℕ → Prop} {σ τ υ : State ℕ A} (h : Moves c n mine σ τ) (h' : Moves c m mine τ υ) :
    Moves c (n + m) mine σ υ :=
  ⟨h.upto.trans h'.upto, h'.luck ∘ h.luck, fun pid hp hm => by
    rw [h'.other pid (lt_of_lt_of_le hp h.steps.keeps.2.2) hm, h.other pid hp hm]⟩
theorem Moves.mono {mine mine' : ℕ → Prop} {σ τ : State ℕ A} (h : Moves c n mine σ τ)
    (hm : ∀ pid < σ.procs.length, mine pid → mine' pid) : Moves c n mine' σ τ :=
  ⟨h.upto, h.luck, fun pid hp hn => h.other pid hp fun e => hn (hm pid hp e)⟩
theorem act_moves {σ : State ℕ A} {pid : ℕ} {x : Proc ℕ A} {a : Local ℕ A} {r : Res ℕ A}
    (hx : σ.running pid = some x) (hr : c.act Faults.none (c.auth σ) x a = some r) (hs : ∀ y ∈ r.facts, Soft y)
    (hN : Nice (.loc pid a) := by trivial) :
    Moves c 1 (· = pid) σ (σ.add pid x r) ∧ (σ.add pid x r).running pid = some (addMem r.facts x) := by
  refine ⟨⟨Upto.act (step_loc hx hr), fun hL => ?_, fun pid' _ hn => running_add_other hn⟩, running_add_self hx⟩
  have k : ∀ y, (σ.add pid x r).Had y → loud y = true → (∀ s acks, y ≠ .echoed (.fix s acks)) → σ.Had y :=
    fun y hy hl hn => (had_add_inv hx hy).resolve_left fun hm => by
      rcases hs y hm with e | ⟨s, acks, e⟩
      · rw [e] at hl; cases hl
      · exact hn s acks e
  exact ⟨fun s b sts h => hL.1 s b sts (k _ h rfl (by simp)), fun dg h => hL.2.1 dg (k _ h rfl (by simp)),
    fun s st j pf h => hL.2.2.1 s st j pf (k _ h rfl (by simp)),
    fun s st j l Ds pf xs h => hL.2.2.2 s st j l Ds pf xs (k _ h rfl (by simp))⟩
theorem read_moves {σ : State ℕ A} {pid w : ℕ} {x : Proc ℕ A} {e : Entry ℕ A} (hx : σ.running pid = some x)
    (he : c.valid Faults.none (c.auth σ) w (x.logs w) e = true) :
    ∃ τ, Moves c 1 (· = pid) σ τ ∧ τ.running pid = some (readProc x w e) := by
  have hup : x.up = true := by
    simp only [State.running, Option.filter_eq_some_iff] at hx
    exact hx.2
  have h1 : c.step Faults.none (Act.read pid w e) σ = some { σ with procs := σ.procs.set pid (readProc x w e) } := by
    rw [step_read hx he]; rfl
  exact ⟨_, ⟨Upto.act h1, noLuck_read hx, fun _ _ hn => running_set_other hn⟩, running_set_self hx hup⟩
theorem in_turn {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} {R : ℕ → Proc ℕ A → Prop} {Q : ℕ → State ℕ A → Prop}
    (hQ : ∀ j τ τ', Steps c Faults.none τ τ' → Q j τ → Q j τ') {σ0 : State ℕ A} :
    ∀ (js : List ℕ) (σ : State ℕ A), js.Nodup → (∀ j ∈ js, ∀ k ∈ js, p j = p k → j = k) → Steps c Faults.none σ0 σ →
    (∀ j ∈ js, σ.running (p j) = some (x j)) →
    (∀ j ∈ js, ∀ τ, Steps c Faults.none σ0 τ → τ.running (p j) = some (x j) →
      ∃ τ' y, Moves c n (· = p j) τ τ' ∧ τ'.running (p j) = some y ∧ R j y ∧ Q j τ') →
    ∃ (σ' : State ℕ A) (y : ℕ → Proc ℕ A), Moves c (js.length * n) (fun pid => ∃ j ∈ js, pid = p j) σ σ' ∧
      ∀ j ∈ js, σ'.running (p j) = some (y j) ∧ R j (y j) ∧ Q j σ'
  | [], σ, _, _, _, _, _ => ⟨σ, x, Moves.refl _ σ, by simp⟩
  | j :: js, σ, hn, hinj, h0, hrun, hmove => by
    rw [List.nodup_cons] at hn
    obtain ⟨τ, y0, m1, r1, R1, Q1⟩ := hmove j List.mem_cons_self σ h0 (hrun j List.mem_cons_self)
    have hne : ∀ k ∈ js, p k ≠ p j := fun k hk e =>
      hn.1 (hinj k (List.mem_cons_of_mem _ hk) j List.mem_cons_self e ▸ hk)
    obtain ⟨σ', y, m2, h2⟩ := in_turn hQ js τ hn.2
      (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) (h0.trans m1.steps)
      (fun k hk => by
        have hr := hrun k (List.mem_cons_of_mem _ hk)
        rw [m1.other _ (running_lt hr) (hne k hk), hr])
      (fun k hk => hmove k (List.mem_cons_of_mem _ hk))
    refine ⟨σ', Function.update y j y0, ((m1.mono fun pid _ e => ⟨j, List.mem_cons_self, e⟩).trans
      (m2.mono fun pid _ ⟨k, hk, e⟩ => ⟨k, List.mem_cons_of_mem _ hk, e⟩)).le
        (by rw [List.length_cons, Nat.succ_mul]; omega), fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk'
    · rw [Function.update_self]
      exact ⟨by rw [m2.other _ (running_lt r1) fun ⟨l, hl, e⟩ => hne l hl e.symm, r1], R1, hQ _ _ _ m2.steps Q1⟩
    · have hkj : k ≠ j := fun e => hn.1 (e ▸ hk')
      rw [Function.update_of_ne hkj]
      exact h2 k hk'
end
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem start_moves (σ : State ℕ A) {q : ℕ} (hq : c.cor q = false) (h4 : q < 4) :
    ∃ τ, Moves c 1 (· = σ.procs.length) σ τ ∧ τ.running σ.procs.length = some (newProc q σ.procs.length) ∧
      τ.procs.length = σ.procs.length + 1 := by
  have k : ∀ y, ({ σ with procs := σ.procs ++ [newProc q σ.procs.length] } : State ℕ A).Had y → σ.Had y := by
    rintro y ⟨z, hz, hy⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨z, hz, hy⟩
    · rw [List.mem_singleton.1 hz] at hy; cases hy
  refine ⟨{ σ with procs := σ.procs ++ [newProc q σ.procs.length] }, ⟨Upto.act (step_start hq 0) trivial h4, fun hL =>
    ⟨fun s b sts h => hL.1 s b sts (k _ h), fun dg h => hL.2.1 dg (k _ h), fun s st j pf h => hL.2.2.1 s st j pf (k _ h),
      fun s st j l Ds pf xs h => hL.2.2.2 s st j l Ds pf xs (k _ h)⟩, fun pid hp _ => ?_⟩, ?_, by simp⟩
  · simp [State.running, List.getElem?_append_left hp]
  · simp [State.running, newProc]
theorem approve_moves {σ : State ℕ A} {pid : ℕ} {x : Proc ℕ A} {y : Task ℕ A} (hx : σ.running pid = some x)
    (hy : c.mayApprove y = true) (hN : Nice (.approve pid y) := by trivial) :
    ∃ τ, Moves c 1 (· = pid) σ τ ∧ τ.running pid = some (addMem [.ok y] x) ∧ τ.procs.length = σ.procs.length :=
  ⟨_, ⟨Upto.act (step_approve hx hy), fun hL => noLuck_add hx hL (by simp [loud]),
    fun _ _ hn => running_add_other hn⟩, running_add_self hx, by simp [State.add]⟩
theorem give_arrives {σ : State ℕ A} {pid p j : ℕ} {x : Proc ℕ A} {s : Sid ℕ A} {v : Share A}
    (hx : σ.running pid = some x) (hm : InNet σ p x.party (.give s j v)) (hcur : c.current x s = true)
    (hj : s.party' j = some x.party) (hp : p ∈ s.committee.ps) (ha : x.approvesTask s = true) (hn : x.givenBy p s = none) :
    ∃ τ, Moves c 1 (· = pid) σ τ ∧ τ.running pid = some (addMem [.given p s v] x) := by
  obtain ⟨idx, pid0, e⟩ := hm
  have h := step_arrive (c := c) hx e rfl
  have ht : c.take Faults.none (c.auth σ) x p (.give s j v) = [.given p s v] := by
    simp [Ctx.take, Ctx.takeGive, hcur, hj, hp, ha, hn, Faults.none]
  simp only [ht] at h
  exact ⟨_, ⟨Upto.act h, fun hL => noLuck_add hx hL (by simp [loud]), fun _ _ hn => running_add_other hn⟩,
    running_add_self hx⟩
theorem target_acks {σ : State ℕ A} {s : Sid ℕ A} {pub : Pub ℕ A} {j : ℕ} (hj : j ∈ positions4) (h4 : Four s)
    (hr : s.committee = r4) (ht : s.hd.target = r4) (hok : c.committeeOk r4 = true) (hcor : c.cor (j - 1) = false)
    (hopen : Ctx.openOk Faults.none s = true) (hbin : binaryOpenings (giveAt c s pub j 0) = true)
    (hnet : ∀ h ∈ [1, 2, 3], InNet σ (h - 1) (j - 1) (.give s j (giveAt c s pub j h))) :
    ∃ τ r, Moves c 10 (fun _ => False) σ τ ∧ c.auth τ (j - 1) (ackOf c s pub j r) = true := by
  have hN : 8 ≤ c.I.N := by
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.2
  have hpj : s.party' j = some (j - 1) := by
    simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rw [Sid.party', ht]
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  have hposn : positionIn s.hd.target (j - 1) = some j := by
    simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rw [ht]
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  have hph : ∀ h ∈ [1, 2, 3], s.party h = some (h - 1) := by
    intro h hh
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
    rw [Sid.party, hr]
    rcases hh with rfl | rfl | rfl <;> rfl
  obtain ⟨σ1, m1, r1, -⟩ := start_moves (c := c) σ hcor (by simp at hj; omega)
  obtain ⟨σ2, m2, r2, -⟩ := approve_moves (c := c) (y := .committee r4) r1 hok
  obtain ⟨σ3, m3, r3, -⟩ := approve_moves (c := c) (y := .task s.hd.kind s.hd.tag s.out r4 r4) r2 rfl
  obtain ⟨σ4, m4, r4'⟩ := read_moves (c := c) (w := s.hd.sequencer) (e := .opn s) r3 (by simp [Ctx.valid, hopen])
  set x4 := readProc (addMem [.ok (.task s.hd.kind s.hd.tag s.out r4 r4)] (addMem [.ok (.committee r4)]
    (newProc (A := A) (j - 1) σ.procs.length))) s.hd.sequencer (.opn s) with hx4
  have hcur : ∀ ys, c.current (addMem ys x4) s = true := fun ys => by
    simp [Ctx.current, Proc.lg, hx4, readProc, logWith, addMem, newProc, Log.isOpen, Log.certified]
  have happ : ∀ ys, (addMem ys x4).approvesTask s = true := fun ys => by
    simp [Proc.approvesTask, Proc.has, hx4, readProc, addMem, hr, ht]
  have M4 := ((m1.trans m2).trans m3).trans m4
  have hps : ∀ q ∈ [0, 1, 2], q ∈ s.committee.ps := by rw [hr]; decide
  obtain ⟨σ5, m5, r5⟩ := give_arrives (c := c) (x := addMem [] x4) (p := 0) (j := j) (s := s) r4'
    (M4.steps.inNet (hnet 1 (by simp))) (hcur _) hpj (hps 0 (by simp)) (happ _)
    (by simp [Proc.givenBy, hx4, readProc, addMem, newProc])
  rw [addMem_addMem] at r5
  obtain ⟨σ6, m6, r6⟩ := give_arrives (c := c) (p := 1) (j := j) (s := s) r5
    ((M4.trans m5).steps.inNet (hnet 2 (by simp))) (hcur _) hpj (hps 1 (by simp)) (happ _)
    (by simp [Proc.givenBy, hx4, readProc, addMem, newProc])
  rw [addMem_addMem] at r6
  obtain ⟨σ7, m7, r7⟩ := give_arrives (c := c) (p := 2) (j := j) (s := s) r6
    (((M4.trans m5).trans m6).steps.inNet (hnet 3 (by simp))) (hcur _) hpj (hps 2 (by simp)) (happ _)
    (by simp [Proc.givenBy, hx4, readProc, addMem, newProc])
  rw [addMem_addMem] at r7
  set x7 := addMem ([Fact.given 2 s (giveAt c s pub j 3)] ++ ([.given 1 s (giveAt c s pub j 2)] ++
    ([.given 0 s (giveAt c s pub j 1)] ++ []))) x4 with hx7
  have hvec : ∀ h ∈ [1, 2, 3], Ctx.givenVec Faults.none x7 s h = flat (giveAt c s pub j h) := by
    intro h hh
    rw [Ctx.givenVec, hph h hh]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> simp [Proc.givenBy, hx7, addMem]
  have hP : PolyList K s.f fun h => flat (giveAt c s pub j h) := Output.polyList_trueGive pub j
  have hd := decode_polyList c hP (js := [1, 2, 3]) (by decide) (by intro l hl; simp at hl; omega)
    (by rw [h4.2.1]; decide) hvec
  have hlen : (flat (giveAt c s pub j 0)).length = 2 * s.chunks' := by
    rw [Output.flat_length, giveAt, Ctx.giveVals, Output.newShare_length]
  simp only [hlen] at hd
  have hdec : c.act Faults.none (c.auth σ7) x7 (.out (.decode s [1, 2, 3])) =
      some { facts := [.decoded s (giveAt c s pub j 0)] } := by
    have h0 : x7.decodedAt s = none := by simp [Proc.decodedAt, hx7, hx4, readProc, addMem, newProc]
    have hq : Ctx.quorum Faults.none s = 3 := by simp [Ctx.quorum, Faults.none, h4.2.1]
    have hg : Ctx.giveDeg Faults.none s [1, 2, 3] = s.f := by simp [Ctx.giveDeg, Faults.none]
    have hpa : pairsAt (flat (giveAt c s pub j 0)) 0 s.chunks' = giveAt c s pub j 0 := Output.pairsAt_newShare ..
    simp only [Ctx.act, Ctx.actOut, Ctx.actDecode, h0, hq, hg, hd.1, hd.2, hpa, h4.2.2]
    simp
  obtain ⟨m8, r8⟩ := act_moves r7 hdec (by simp [Soft, loud])
  set σ8 := σ7.add σ.procs.length x7 { facts := [.decoded s (giveAt c s pub j 0)] }
  set x8 := addMem [Fact.decoded s (giveAt c s pub j 0)] x7 with hx8
  have hack : c.act Faults.none (c.auth σ8) x8 (.out (.ack s)) =
      some { facts := [.obj (j - 1) (ackOf c s pub j σ.procs.length)], sigs := [ackOf c s pub j σ.procs.length],
             posts := toParties s s.members (.obj (j - 1) (ackOf c s pub j σ.procs.length)) } := by
    have h1 : x8.party = j - 1 := rfl
    have h2 : x8.life = σ.procs.length := rfl
    have h3 : x8.decodedAt s = some (giveAt c s pub j 0) := by simp [Proc.decodedAt, hx8, addMem]
    have h5 : x8.has (.obj (j - 1) (ackOf c s pub j σ.procs.length)) = false := by
      simp [Proc.has, hx8, hx7, hx4, readProc, addMem, newProc]
    simp only [ackOf] at h5
    simp [Ctx.act, Ctx.actOut, Ctx.actAck, h1, h2, h3, hposn, hbin, Ctx.signObj, h5, Faults.none, ackOf]
  obtain ⟨m9, -⟩ := act_moves r8 hack (by simp [Soft, loud])
  refine ⟨_, σ.procs.length, (((((((M4.trans m5).trans m6).trans m7).trans m8).trans m9)).mono
    fun pid hp e => absurd e (by omega)).le, ?_⟩
  have h1 : x8.party = j - 1 := rfl
  simp [Ctx.auth, State.add, h1]
theorem member_gives {s : Sid ℕ A} {D : Stmts ℕ A} {vals : List (Step × List A)} {h pid : ℕ}
    (ht : s.hd.target = r4) (hk : s.hd.kind ≠ .sign) (hruns : c.circ.runs s (shape1 c s D) vals .give = true) :
    ∀ (ks : List ℕ) (σ : State ℕ A) (x : Proc ℕ A), (∀ k ∈ ks, k ∈ positions4) → σ.running pid = some x → CalmAt c s D h x →
    x.openedAll s (c.circ.reads s (shape1 c s D) .give) = some vals → (x.lg s).decision s .fix = none →
    ∃ τ Y, Moves c ks.length (· = pid) σ τ ∧ τ.running pid = some (addMem Y x) ∧ (∀ y ∈ Y, GiveFact s y) ∧
      ∀ k ∈ ks, InNet τ x.party (k - 1) (.give s k (giveAt c s (givePub D vals) k h))
  | [], σ, x, _, hx, _, _, _ => ⟨σ, [], Moves.refl _ σ, hx, by simp, by simp⟩
  | k :: ks, σ, x, hks, hx, hc, hv, hf => by
    have hk4 := hks k List.mem_cons_self
    have hpk : s.party' k = some (k - 1) := by
      simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hk4
      rw [Sid.party', ht]
      rcases hk4 with rfl | rfl | rfl | rfl <;> rfl
    have hg : c.gate Faults.none x s .give 1 = some (givePub D vals) :=
      gate_calm hc rfl hv (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, hk⟩) hruns
    have he : c.giveVals Faults.none s (givePub D vals) k (c.myPt x s) = giveAt c s (givePub D vals) k h :=
      giveVals_congr (hc.agree rfl) k
    obtain ⟨sh, hl⟩ := hc.live
    set own : List (Fact ℕ A) := if k - 1 = x.party ∧ (x.givenBy (k - 1) s).isNone then
      [.given (k - 1) s (giveAt c s (givePub D vals) k h)] else [] with hown
    have hact : c.act Faults.none (c.auth σ) x (.out (.give s k)) =
        some { facts := .used s .give 1 (givePub D vals) :: own,
               posts := [(k - 1, .give s k (giveAt c s (givePub D vals) k h))] } := by
      simp only [Ctx.act, Ctx.actOut, Ctx.actGive, hl, hg, hpk, Option.bind_some, Ctx.stepPt_none, he, hf, hown]
      simp [Faults.none]
    have hG : ∀ y ∈ Fact.used s .give 1 (givePub D vals) :: own, GiveFact s y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl ⟨_, rfl⟩
      · rw [hown] at hy
        split_ifs at hy
        · exact .inr ⟨_, _, List.mem_singleton.1 hy⟩
        · cases hy
    obtain ⟨m1, r1⟩ := act_moves hx hact fun y hy => by
      rcases hG y hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact .inl rfl
    obtain ⟨τ, Y, m2, r2, hY, hnet⟩ := member_gives ht hk hruns ks _ _ (fun l hl => hks l (List.mem_cons_of_mem _ hl)) r1
      (hc.addMem fun y hy => by rcases hG y hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)
      (by
        rw [← hv]
        exact openedAll_congr fun st _ => openedAt_addMem fun xs hy => by
          rcases hG _ hy with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e) hf
    refine ⟨τ, Y ++ (.used s .give 1 (givePub D vals) :: own), (m1.trans m2).le (by rw [List.length_cons]; omega),
      by rw [r2, addMem_addMem], fun y hy => ?_,
      fun l hl => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hY y hy
      · exact hG y hy
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact m2.steps.inNet ⟨σ.net.length, pid, by simp [State.add]⟩
      · exact hnet l hl
theorem give_phase {σ : State ℕ A} {s : Sid ℕ A} {D : Stmts ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}
    {vals : List (Step × List A)} (h : Four4 c σ s D p x) (hr : s.committee = r4) (ht : s.hd.target = r4)
    (hok : c.committeeOk r4 = true) (hcor : ∀ q < 4, c.cor q = false) (hopen : Ctx.openOk Faults.none s = true)
    (hk : s.hd.kind ≠ .sign) (hruns : c.circ.runs s (shape1 c s D) vals .give = true)
    (hv : ∀ j ∈ positions4, (x j).openedAll s (c.circ.reads s (shape1 c s D) .give) = some vals)
    (hf : ∀ j ∈ positions4, ((x j).lg s).decision s .fix = none)
    (hbin : ∀ j ∈ positions4, binaryOpenings (giveAt c s (givePub D vals) j 0) = true) :
    ∃ (τ : State ℕ A) (Y : ℕ → List (Fact ℕ A)) (r : ℕ → ℕ), Moves c 100 (fun pid => ∃ j ∈ positions4, pid = p j) σ τ ∧
      ∀ j ∈ positions4, τ.running (p j) = some (addMem (Y j) (x j)) ∧ (∀ y ∈ Y j, GiveFact s y) ∧
        c.auth τ (j - 1) (ackOf c s (givePub D vals) j (r j)) = true := by
  obtain ⟨σ1, y, m1, h1⟩ := in_turn (c := c) (n := 4) (p := p) (x := x)
    (R := fun j y => ∃ Y, y = addMem Y (x j) ∧ ∀ z ∈ Y, GiveFact s z)
    (Q := fun j τ => ∀ k ∈ positions4, InNet τ (x j).party (k - 1) (.give s k (giveAt c s (givePub D vals) k j)))
    (fun j τ τ' hs hq k hk => hs.inNet (hq k hk)) (σ0 := σ) positions4 σ (by decide) h.inj Relation.ReflTransGen.refl h.run
    (fun j hj τ _ hx => by
      obtain ⟨τ', Y, m, r, hY, hn⟩ := member_gives ht hk hruns positions4 τ (x j) (fun _ h => h) hx (h.calm j hj) (hv j hj)
        (hf j hj)
      exact ⟨τ', _, m, r, ⟨Y, rfl, hY⟩, hn⟩)
  have hparty : ∀ j ∈ positions4, (x j).party = j - 1 := by
    intro j hj
    have e := (h.calm j hj).party
    rw [Sid.party, hr] at e
    simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact (Option.some.inj e).symm
  have one : ∀ j ∈ positions4, ∀ τ, Steps c Faults.none σ1 τ →
      ∃ τ' r, Moves c 10 (fun _ => False) τ τ' ∧ c.auth τ' (j - 1) (ackOf c s (givePub D vals) j r) = true :=
    fun j hj τ hs => target_acks hj h.four hr ht hok (hcor _ (by simp at hj; omega)) hopen (hbin j hj) fun l hl => by
      have hl4 : l ∈ positions4 := by simp at hl ⊢; omega
      rw [← hparty l hl4]
      exact hs.inNet ((h1 l hl4).2.2 j hj)
  obtain ⟨τ1, a1, n1, u1⟩ := one 1 (by simp) σ1 Relation.ReflTransGen.refl
  obtain ⟨τ2, a2, n2, u2⟩ := one 2 (by simp) τ1 n1.steps
  obtain ⟨τ3, a3, n3, u3⟩ := one 3 (by simp) τ2 (n1.trans n2).steps
  obtain ⟨τ4, a4, n4, u4⟩ := one 4 (by simp) τ3 ((n1.trans n2).trans n3).steps
  have N := ((n1.trans n2).trans n3).trans n4
  choose! Y hY using fun j hj => (h1 j hj).2.1
  refine ⟨τ4, Y, fun j => if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3 else a4,
    (m1.trans (N.mono fun _ _ e => e.elim)).le (by decide), fun j hj => ⟨?_, (hY j hj).2, ?_⟩⟩
  · rw [N.other _ (running_lt (h1 j hj).1) id, (h1 j hj).1, (hY j hj).1]
  · simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ((n2.trans n3).trans n4).steps.auth u1
    · exact (n3.trans n4).steps.auth u2
    · exact n4.steps.auth u3
    · exact u4
end
end JoinRun.Kg
end Gyre.Async
