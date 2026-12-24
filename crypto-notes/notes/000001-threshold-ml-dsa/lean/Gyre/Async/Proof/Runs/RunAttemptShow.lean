import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunOpen

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

def showRes (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) : Res ℕ A :=
  { facts := .used s st 1 pub :: toAll s j fun _ => .shown st (trueVals c s pub st j) }

theorem showRes_facts (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) :
    StepFacts s st (showRes c s pub st j).facts :=
  StepFacts.append (ys := [_]) (fun z hz => by simp at hz; subst hz; simp [stepOfFact, loud])
    (stepFacts_toAll fun _ => rfl)

theorem act_showPts {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (hc : CalmAt c s D j y) (hf : Fresh y s st)
    (hg : c.gate Faults.none y s st 1 = some pub) (hp : pub.deals = [D]) (hm : c.modeOn Faults.none s pub st = .shw)
    (hne : trueVals c s pub st 0 ≠ []) (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.showPts s st)) = some (showRes c s pub st j) := by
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
  have hu : y.usedStep s st 1 = false := hf.usedStep 1
  simp only [Ctx.act, Ctx.actCalc, Ctx.actShowPts, hl, Option.bind_some, hg, Ctx.stepPt_none, hv, hne', hm, hu, Faults.none]
  simp [showRes]

theorem act_showDec {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (h4 : Four s) (hN : 4 ≤ c.I.N)
    (hlive : ∃ sh, c.live y s = some (j, sh)) (hused : y.usedStep s st 1 = true) (hopen : y.openedAt s st = none)
    (hm : c.modeOn Faults.none s pub st = .shw)
    (hvec : ∀ h ∈ [1, 2, 3], y.vecOf s h (16, some st, 1, 0) = some (trueVals c s pub st h))
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.showDec s st [1, 2, 3] (trueVals c s pub st 0).length)) =
      some { facts := [.opened s st (padded s.f (trueVals c s pub st 0))] } := by
  obtain ⟨sh, hl⟩ := hlive
  obtain ⟨hn, hf, hmem⟩ := h4
  have hP : PolyList K s.f (fun h => trueVals c s pub st h) :=
    stepVals_polyList c Faults.none s pub st (by rw [hm]; decide) fun i H v => truePt_isPoly c s i H v
  have hd := decode_polyList c hP (js := [1, 2, 3]) (by decide) (by intro l hl; simp at hl; omega)
    (by rw [hf]; decide) (vec := fun h => (y.vecOf s h (16, some st, 1, 0)).getD []) (fun h hh => by rw [hvec h hh]; rfl)
  have hposn : positionSet s.n [1, 2, 3] = true := by rw [hn]; decide
  have hq : Ctx.quorum Faults.none s = 3 := by simp [Ctx.quorum, Faults.none, hf]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actShowDec, hl, Option.bind_some, hused, hopen, Ctx.decodes, hposn, hq,
    Ctx.looseLengths, Faults.none, Bool.false_or, Bool.false_and, Bool.true_and, Option.isNone_none, List.length_cons,
    List.length_nil]
  try simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [hd.1, hd.2, List.all_cons, List.all_nil, hvec 1 (by simp), hvec 2 (by simp), hvec 3 (by simp),
    Option.isSome_some, Bool.and_self, Bool.and_true]
  rfl

end JoinRun
end Gyre.Async
