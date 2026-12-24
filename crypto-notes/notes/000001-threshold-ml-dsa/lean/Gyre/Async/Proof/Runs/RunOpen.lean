import Gyre.Async.Proof.Runs.RunCalm
import Gyre.Async.Proof.Runs.RunRound

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

structure Four4 (c : Ctx K A ℕ) (σ : State ℕ A) (s : Sid ℕ A) (D : Stmts ℕ A) (p : ℕ → ℕ) (x : ℕ → Proc ℕ A) :
    Prop where
  four : Four s
  inj : ∀ j ∈ [1, 2, 3, 4], ∀ k ∈ [1, 2, 3, 4], p j = p k → j = k
  run : ∀ j ∈ [1, 2, 3, 4], σ.running (p j) = some (x j)
  calm : ∀ j ∈ [1, 2, 3, 4], CalmAt c s D j (x j)

variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

def trueVals (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) : List A :=
  c.stepVals Faults.none s pub st (c.truePt s j)

def toKingsRes (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) : Res ℕ A :=
  { facts := .used s st 1 pub :: toAll s j fun k => .toKing st (kingVec s.f (trueVals c s pub st j) k) }

theorem act_toKings {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (hc : CalmAt c s D j y) (hf : Fresh y s st)
    (hg : c.gate Faults.none y s st 1 = some pub) (hp : pub.deals = [D]) (hm : c.modeOn Faults.none s pub st = .opn)
    (hst : st ≠ .give) (hne : trueVals c s pub st 0 ≠ []) (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.toKings s st)) = some (toKingsRes c s pub st j) := by
  obtain ⟨sh, hl⟩ := hc.live
  have hv : c.stepVals Faults.none s pub st (c.myPt y s) = trueVals c s pub st j :=
    stepVals_congr (hc.agree hp) st
  have hne' : trueVals c s pub st j ≠ [] := by
    intro e
    apply hne
    have := stepVals_length c Faults.none s pub st (c.truePt s j) (c.truePt s 0)
    simp only [trueVals] at e ⊢
    rw [e, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  have hu : y.usedStep s st 1 = false := by
    simp only [Proc.usedStep, List.any_eq_false]
    intro z hz
    have := hf z hz
    cases z <;> simp_all [stepOfFact]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actToKings, hl, Option.bind_some, hg, Ctx.stepPt_none, hv, hne', hm, hst, hu,
    Faults.none]
  simp [toKingsRes, hst]

theorem mem_toAll {s : Sid ℕ A} {j : ℕ} {pay : ℕ → Pay ℕ A} {z : Fact ℕ A} (hz : z ∈ toAll s j pay) :
    z = .got s j (pay j) ∨ ∃ l ∈ s.members, l ≠ j ∧ z = .made s l (pay l) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
  by_cases e : l = j
  · subst e; simp
  · simp only [e, if_false]; exact .inr ⟨l, hl, e, rfl⟩

theorem got_mem_toAll {s : Sid ℕ A} {j : ℕ} (pay : ℕ → Pay ℕ A) (hj : j ∈ s.members) :
    Fact.got s j (pay j) ∈ toAll s j pay :=
  List.mem_map.2 ⟨j, hj, by simp⟩

theorem made_mem_toAll {s : Sid ℕ A} {j l : ℕ} (pay : ℕ → Pay ℕ A) (hl : l ∈ s.members) (hlj : l ≠ j) :
    Fact.made s l (pay l) ∈ toAll s j pay :=
  List.mem_map.2 ⟨l, hl, by simp [hlj]⟩

theorem Fresh.frame_none {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} (hf : Fresh y s st) {h : ℕ} {nm : Name}
    (hnm : nm.2.1 = some st) : y.frame s h nm = none := by
  unfold Proc.frame
  rw [List.find?_eq_none]
  intro pay hp e
  obtain ⟨z, hz, hzp⟩ := List.mem_filterMap.1 hp
  cases z <;> simp only [reduceCtorEq] at hzp
  rename_i s' h' pay'
  split_ifs at hzp with e'
  obtain ⟨rfl, rfl⟩ := e'
  cases hzp
  apply hf _ hz
  simp only [decide_eq_true_eq] at e
  simp [stepOfFact, e, hnm]

theorem Fresh.usedStep {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} (hf : Fresh y s st) (run : ℕ) :
    y.usedStep s st run = false := by
  simp only [Proc.usedStep, List.any_eq_false]
  intro z hz
  have := hf z hz
  cases z <;> simp_all [stepOfFact]

theorem calm_of_step {z : Fact ℕ A} {s : Sid ℕ A} {st : Step} (h : stepOfFact z = some (s, st)) :
    (∀ s j sh, z ≠ .joined s j sh) ∧ (∀ e, z ≠ .held e) ∧ ∀ s i H xs, z ≠ .pts s i H xs := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rintro rfl <;> simp [stepOfFact] at h

def kingRes (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (k : ℕ) : Res ℕ A :=
  { facts := .king s st 1 :: toAll s k fun _ => .fromKing st 1 (kingVec s.f (trueVals c s pub st 0) k) }

theorem act_king {k : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (h4 : Four s) (hN : 4 ≤ c.I.N)
    (hlive : ∃ sh, c.live y s = some (k, sh)) (hused : y.usedStep s st 1 = true) (hking : y.has (.king s st 1) = false)
    (hm : c.modeOn Faults.none s pub st = .opn)
    (hvec : ∀ h ∈ [1, 2, 3], y.vecOf s h (10, some st, 1, 0) = some (kingVec s.f (trueVals c s pub st h) k))
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.king s st [1, 2, 3] (kingVec s.f (trueVals c s pub st 0) k).length)) =
      some (kingRes c s pub st k) := by
  obtain ⟨sh, hl⟩ := hlive
  obtain ⟨hn, hf, hmem⟩ := h4
  have hP : PolyList K s.f (fun h => kingVec s.f (trueVals c s pub st h) k) :=
    trueVec_polyList c Faults.none s pub st (by rw [hm]; decide) k
  have hd := decode_polyList c hP (js := [1, 2, 3]) (by decide) (by intro l hl; simp at hl; omega)
    (by rw [hf]; decide) (vec := fun h => (y.vecOf s h (10, some st, 1, 0)).getD []) (fun h hh => by rw [hvec h hh]; rfl)
  have hposn : positionSet s.n [1, 2, 3] = true := by rw [hn]; decide
  have hq : Ctx.quorum Faults.none s = 3 := by simp [Ctx.quorum, Faults.none, hf]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actKing, hl, Option.bind_some, hused, hking, Ctx.decodes, hposn, hq,
    Ctx.looseLengths, Faults.none, Bool.false_or, Bool.false_and, Bool.true_and, Bool.not_false, List.length_cons,
    List.length_nil]
  try simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [hd.1, hd.2, List.all_cons, List.all_nil, hvec 1 (by simp), hvec 2 (by simp), hvec 3 (by simp),
    Option.isSome_some, Bool.and_self, Bool.and_true, ↓reduceIte]
  rfl

theorem act_opened {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (h4 : Four s)
    (hlive : ∃ sh, c.live y s = some (j, sh)) (hused : y.usedStep s st 1 = true) (hopen : y.openedAt s st = none)
    (hvec : ∀ k ∈ [1, 2, 3], y.vecOf s k (11, some st, 1, 0) = some (kingVec s.f (trueVals c s pub st 0) k))
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.opened s st [1, 2, 3] (colsOf s.f (trueVals c s pub st 0)))) =
      some { facts := [.opened s st (padded s.f (trueVals c s pub st 0))] } := by
  obtain ⟨sh, hl⟩ := hlive
  obtain ⟨hn, hf, hmem⟩ := h4
  have hposn : positionSet s.n [1, 2, 3] = true := by rw [hn]; decide
  have hq : Ctx.quorum Faults.none s = 3 := by simp [Ctx.quorum, Faults.none, hf]
  have hcols : (colsOf s.f (trueVals c s pub st 0)).all (fun col => decide (col.length = s.f + 1)) = true := by
    simp [colsOf]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actOpened, hl, Option.bind_some, hused, hopen, hposn, hq, hcols,
    Faults.none, Bool.false_or, Bool.true_and, Option.isNone_none, List.length_cons, List.length_nil, decide_true]
  simp only [List.all_cons, List.all_nil, hvec 1 (by simp), hvec 2 (by simp), hvec 3 (by simp), kingVec,
    decide_true, Bool.and_self, if_true, padded]

def StepFacts (s : Sid ℕ A) (st : Step) (ys : List (Fact ℕ A)) : Prop :=
  ∀ z ∈ ys, stepOfFact z = some (s, st) ∧ loud z = false

theorem StepFacts.append {s : Sid ℕ A} {st : Step} {ys zs : List (Fact ℕ A)} (h1 : StepFacts s st ys)
    (h2 : StepFacts s st zs) : StepFacts s st (ys ++ zs) := fun z hz => by
  rcases List.mem_append.1 hz with h | h
  · exact h1 z h
  · exact h2 z h

theorem stepFacts_toAll {s : Sid ℕ A} {st : Step} {j : ℕ} {pay : ℕ → Pay ℕ A} (hp : ∀ l, (pay l).name.2.1 = some st) :
    StepFacts s st (toAll s j pay) := fun z hz => by
  rcases mem_toAll hz with rfl | ⟨l, -, -, rfl⟩ <;> simp [stepOfFact, hp, loud]

theorem toKingsRes_facts (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) :
    StepFacts s st (toKingsRes c s pub st j).facts :=
  StepFacts.append (ys := [_]) (fun z hz => by simp at hz; subst hz; simp [stepOfFact, loud])
    (stepFacts_toAll fun _ => rfl)

theorem kingRes_facts (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (k : ℕ) :
    StepFacts s st (kingRes c s pub st k).facts :=
  StepFacts.append (ys := [_]) (fun z hz => by simp at hz; subst hz; simp [stepOfFact, loud])
    (stepFacts_toAll fun _ => rfl)

theorem stepFacts_round {s : Sid ℕ A} {st : Step} {pay : ℕ → ℕ → Pay ℕ A} (hp : ∀ j k, (pay j k).name.2.1 = some st)
    {k : ℕ} {G : List (Fact ℕ A)}
    (hG : ∀ z ∈ G, (∃ j, (j, k) ∈ pairs4 ∧ z = .got s j (pay j k)) ∨ ∃ l, (k, l) ∈ pairs4 ∧ z = .sent s l (pay k l)) :
    StepFacts s st G := fun z hz => by
  rcases hG z hz with ⟨j, -, rfl⟩ | ⟨l, -, rfl⟩ <;> simp [stepOfFact, hp, loud]

theorem mem_layers {y : Proc ℕ A} {ys : List (Fact ℕ A)} {z : Fact ℕ A} (hz : z ∈ (addMem ys y).mem) :
    z ∈ ys ∨ z ∈ y.mem := List.mem_append.1 hz

theorem vecOf_of_frame {y : Proc ℕ A} {s : Sid ℕ A} {h : ℕ} {pay : Pay ℕ A} {xs : List A}
    (hf : y.frame s h pay.name = some pay)
    (hp : pay = .toKing (pay.name.2.1.getD .give) xs ∨ ∃ st run, pay = .fromKing st run xs) :
    y.vecOf s h pay.name = some xs := by
  unfold Proc.vecOf
  rw [hf]
  rcases hp with e | ⟨st, run, e⟩
  · rw [e]; rfl
  · rw [e]; rfl

end JoinRun
end Gyre.Async
