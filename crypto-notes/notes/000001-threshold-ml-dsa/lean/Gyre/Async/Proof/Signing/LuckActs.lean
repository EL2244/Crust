import Mathlib
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.DealingAlg
import Gyre.Async.Proof.Model.OpeningLook
open Gyre.Async.Dealing
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function
set_option linter.unusedSectionVars false

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P)
  (Fm : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → List A → ℕ → Form K A Val)
  (Mk : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → (Val → A) → List A)
  (W : Digest P A → ℕ → A)
  (CF : Sid P A → Shape → Pub P A → Step → ℕ → Proof P A → ℕ → Form K A Wire)
  (CM : Sid P A → Shape → Pub P A → Step → ℕ → Digest P A → A → (Wire → A) → List A)
  (Cw : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → ℕ → A →ₗ[K] A)
  (Pw : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → ℕ → A)

abbrev rp : Ctx K A P :=
  { c with forms := Fm, masked := Mk, digestW := W, chkForms := CF, chkMasked := CM, colW := Cw, coefW := Pw }
def HdAgree (c c' : Ctx K A P) (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf P A)))
    (ms : List A) : Prop :=
  (∀ e, c'.forms s i prev N ro ms e = c.forms s i prev N ro ms e) ∧
    c'.colW s i prev N (ro.take s.n) = c.colW s i prev N (ro.take s.n) ∧ c'.coefW s i prev N ro = c.coefW s i prev N ro

variable {c Fm Mk W CF CM Cw Pw}

theorem live_rp : (rp c Fm Mk W CF CM Cw Pw).live = c.live := rfl
theorem prevFor_rp : (rp c Fm Mk W CF CM Cw Pw).prevFor = c.prevFor := rfl
theorem shapeOn_rp : (rp c Fm Mk W CF CM Cw Pw).shapeOn = c.shapeOn := rfl
theorem myPt_rp : (rp c Fm Mk W CF CM Cw Pw).myPt = c.myPt := rfl
theorem wire_rp : (rp c Fm Mk W CF CM Cw Pw).wire = c.wire := by
  funext F s ys Ds pt w
  unfold Ctx.wire
  rfl
theorem wires_rp : (rp c Fm Mk W CF CM Cw Pw).wires = c.wires := by
  funext F s pub pt
  simp only [Ctx.wires, wire_rp]
  rfl
theorem stepVals_rp : (rp c Fm Mk W CF CM Cw Pw).stepVals = c.stepVals := by
  funext F s pub st pt
  simp only [Ctx.stepVals, wires_rp]
  rfl
theorem serves_rp : (rp c Fm Mk W CF CM Cw Pw).serves = c.serves := by
  funext F s η msgOf L V k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Ctx.serves, ih]; rfl
theorem needs_rp : (rp c Fm Mk W CF CM Cw Pw).needs = c.needs := by
  funext F s η msgOf look st
  simp only [Ctx.needs, Ctx.servedBy, serves_rp]
  rfl
theorem gate_rp : (rp c Fm Mk W CF CM Cw Pw).gate = c.gate := by
  funext F x s st run
  simp only [Ctx.gate, Ctx.pubFor, needs_rp]
  rfl
theorem listLen_rp : (rp c Fm Mk W CF CM Cw Pw).listLen = c.listLen := by
  funext F x s pub st
  simp only [Ctx.listLen, stepVals_rp]
  rfl
theorem mulOn_rp : (rp c Fm Mk W CF CM Cw Pw).mulOn = c.mulOn := by
  funext F x s st run
  simp only [Ctx.mulOn, gate_rp, listLen_rp]
  rfl
theorem decodes_rp : (rp c Fm Mk W CF CM Cw Pw).decodes = c.decodes := by
  funext F x s nm js m
  simp only [Ctx.decodes, Ctx.looseLengths, Ctx.planLen, stepVals_rp]
  rfl
theorem stepPt_rp : (rp c Fm Mk W CF CM Cw Pw).stepPt = c.stepPt := by
  funext F x s pub
  simp only [Ctx.stepPt, wire_rp]
  rfl
theorem colsOn_rp : (rp c Fm Mk W CF CM Cw Pw).colsOn = c.colsOn := by
  funext F s pub st j pt
  simp only [Ctx.colsOn, stepVals_rp, wires_rp]
  rfl
theorem masksOn_rp : (rp c Fm Mk W CF CM Cw Pw).masksOn = c.masksOn := by
  funext F s pub st j pt
  simp only [Ctx.masksOn, wires_rp]
  rfl
theorem giveVals_rp : (rp c Fm Mk W CF CM Cw Pw).giveVals = c.giveVals := by
  funext F s pub j pt
  simp only [Ctx.giveVals, wires_rp]
  rfl
theorem mkItem_rp : (rp c Fm Mk W CF CM Cw Pw).mkItem = c.mkItem := rfl
theorem dealPt_rp : (rp c Fm Mk W CF CM Cw Pw).dealPt = c.dealPt := rfl
theorem dealTot_rp : (rp c Fm Mk W CF CM Cw Pw).dealTot = c.dealTot := rfl
theorem layout_rp : (rp c Fm Mk W CF CM Cw Pw).layout = c.layout := rfl

theorem total_rp : (rp c Fm Mk W CF CM Cw Pw).total = c.total := rfl
theorem totalAt_rp : (rp c Fm Mk W CF CM Cw Pw).totalAt = c.totalAt := rfl
theorem sliceOk_rp : (rp c Fm Mk W CF CM Cw Pw).sliceOk = c.sliceOk := rfl
theorem stubsOk_rp : (rp c Fm Mk W CF CM Cw Pw).stubsOk = c.stubsOk := rfl

section Hd
variable {s : Sid P A} {i : ℕ} {H : Header P A} (h : HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked)
include h
theorem weighs_rp : (rp c Fm Mk W CF CM Cw Pw).weighs s i H = c.weighs s i H := h.2.1
theorem score_rp : (rp c Fm Mk W CF CM Cw Pw).score s i H = c.score s i H := by
  funext tot
  exact congrArg (weighted · tot) h.2.2
theorem agree_rp : (rp c Fm Mk W CF CM Cw Pw).agree s i H = c.agree s i H := by
  funext l k
  simp only [Ctx.agree, weighs_rp h, score_rp h, total_rp, totalAt_rp]
  rfl
theorem leafOk_rp : (rp c Fm Mk W CF CM Cw Pw).leafOk .none s i H = c.leafOk .none s i H := by
  funext l j lf
  simp only [Ctx.leafOk, weighs_rp h, totalAt_rp, sliceOk_rp]
theorem pass_rp (l : ℕ) (key item : List A) : (rp c Fm Mk W CF CM Cw Pw).pass s i H l key item = c.pass s i H l key item := by
  have hF : ∀ e, Fm s i H.prev H.N H.roots H.masked e = c.forms s i H.prev H.N H.roots H.masked e := h.1
  simp only [Ctx.pass, Ctx.totalOk, weighs_rp h, agree_rp h, total_rp, totalAt_rp, hF]
  rfl
theorem testHere_rp {x : Proc P A} (l : ℕ) (lvs : List (Leaf P A)) :
    (rp c Fm Mk W CF CM Cw Pw).testHere .none x s i H l lvs = c.testHere .none x s i H l lvs := by
  simp only [Ctx.testHere, Ctx.agreeOn, agree_rp h]
  rfl
end Hd

theorem testHd_none (x : Proc P A) (g : Flag) (s : Sid P A) (i : ℕ) (H : Header P A) :
    Ctx.testHd .none x g s i H = H := by
  simp [Ctx.testHd, Faults.none]

theorem actGood_rp {x : Proc P A} {s : Sid P A} {i : ℕ} {H : Header P A}
    (hF : HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked) :
    (rp c Fm Mk W CF CM Cw Pw).actGood .none x s i H = c.actGood .none x s i H := by
  simp only [Ctx.actGood, Ctx.passLoose_none, testHd_none, pass_rp hF]
  rfl

theorem actForward_rp {x : Proc P A} {s : Sid P A} {b i l : ℕ}
    (hF : ∀ H, x.firstHd s b i = some H → HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked) :
    (rp c Fm Mk W CF CM Cw Pw).actForward .none x s b i l = c.actForward .none x s b i l := by
  unfold Ctx.actForward
  cases hH : x.firstHd s b i with
  | none => simp
  | some H =>
    simp only [Option.bind_some, leafOk_rp (hF H hH)]
    rfl

theorem actRebuild_rp {x : Proc P A} {s : Sid P A} {b i : ℕ} {hs : List ℕ}
    (hF : ∀ H, Ctx.countedHere .none x s b i = some H → HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked) :
    (rp c Fm Mk W CF CM Cw Pw).actRebuild .none x s b i hs = c.actRebuild .none x s b i hs := by
  unfold Ctx.actRebuild
  cases hH : Ctx.countedHere .none x s b i with
  | none => simp
  | some H =>
    simp only [Option.bind_some, testHd_none, testHere_rp (hF H hH), Ctx.leavesOk, leafOk_rp (hF H hH)]
    rfl

theorem actConfirm_rp {x : Proc P A} {s : Sid P A} {b i l : ℕ}
    (hF : ∀ H, Ctx.countedHere .none x s b i = some H → HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked) :
    (rp c Fm Mk W CF CM Cw Pw).actConfirm .none x s b i l = c.actConfirm .none x s b i l := by
  unfold Ctx.actConfirm
  cases hH : Ctx.countedHere .none x s b i with
  | none => simp
  | some H =>
    simp only [Option.bind_some, testHere_rp (hF H hH), stubsOk_rp]
    rfl

theorem actRelay_rp {x : Proc P A} {s : Sid P A} {b i l : ℕ} {hs : List ℕ}
    (hF : ∀ H, Ctx.countedHere .none x s b i = some H → HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i H.prev H.N H.roots H.masked) :
    (rp c Fm Mk W CF CM Cw Pw).actRelay .none x s b i l hs = c.actRelay .none x s b i l hs := by
  unfold Ctx.actRelay
  cases hH : Ctx.countedHere .none x s b i with
  | none => simp
  | some H =>
    have e : ∀ r h, (rp c Fm Mk W CF CM Cw Pw).helpFrom .none x s b i H r h = c.helpFrom .none x s b i H r h := fun r h => by
      simp only [Ctx.helpFrom, testHd_none, leafOk_rp (hF H hH), agree_rp (hF H hH)]
      rfl
    simp only [Option.bind_some, e]
    rfl

theorem take_roots_rp {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ} {keys : List (List A)} {sh : Share A} :
    ((rp c Fm Mk W CF CM Cw Pw).mkHeader s i prev N keys sh).roots.take s.n = (c.mkHeader s i prev N keys sh).roots.take s.n := by
  rw [Dealing.take_roots_mkHeader, Dealing.take_roots_mkHeader]
  rfl

theorem roots_rp {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ} {keys : List (List A)} {sh : Share A}
    (hC : Cw s i prev N ((c.mkHeader s i prev N keys sh).roots.take s.n) =
      c.colW s i prev N ((c.mkHeader s i prev N keys sh).roots.take s.n)) :
    ((rp c Fm Mk W CF CM Cw Pw).mkHeader s i prev N keys sh).roots = (c.mkHeader s i prev N keys sh).roots := by
  rw [Dealing.take_roots_mkHeader] at hC
  have e1 : (rp c Fm Mk W CF CM Cw Pw).mkRoot = c.mkRoot := rfl
  have e5 : (rp c Fm Mk W CF CM Cw Pw).itemAt = c.itemAt := rfl
  have e6 : (rp c Fm Mk W CF CM Cw Pw).itemVals = c.itemVals := rfl
  simp only [positionRoots] at hC
  simp only [Ctx.mkHeader, e1, mkItem_rp, e5, e6, total_rp, hC]

theorem mkHeader_rp {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ} {keys : List (List A)} {sh : Share A}
    (hM : Mk s i prev N (c.mkHeader s i prev N keys sh).roots (c.dealTot s i prev N keys sh) =
      c.masked s i prev N (c.mkHeader s i prev N keys sh).roots (c.dealTot s i prev N keys sh))
    (hF : HdAgree c (rp c Fm Mk W CF CM Cw Pw) s i prev N (c.mkHeader s i prev N keys sh).roots
      (c.masked s i prev N (c.mkHeader s i prev N keys sh).roots (c.dealTot s i prev N keys sh))) :
    (rp c Fm Mk W CF CM Cw Pw).mkHeader s i prev N keys sh = c.mkHeader s i prev N keys sh := by
  obtain ⟨hF, hC, hP⟩ := hF
  rw [Dealing.take_roots_mkHeader] at hC
  have e1 : (rp c Fm Mk W CF CM Cw Pw).mkRoot = c.mkRoot := rfl
  have e5 : (rp c Fm Mk W CF CM Cw Pw).itemAt = c.itemAt := rfl
  have e6 : (rp c Fm Mk W CF CM Cw Pw).itemVals = c.itemVals := rfl
  simp only [positionRoots] at hC
  simp only [Ctx.mkHeader, e1, mkItem_rp, dealTot_rp, dealPt_rp, e5, e6, total_rp, hC] at hM hF hP ⊢
  rw [hM, hP]
  simp only [hF]

theorem actDeal_rp {x : Proc P A} {s : Sid P A} {b : ℕ} {keys : List (List A)} {N : List ℕ}
    (hD : ∀ y prev, c.live x s = some y → c.prevFor .none x s b = some prev →
      Mk s y.1 prev N (c.mkHeader s y.1 prev N keys y.2).roots (c.dealTot s y.1 prev N keys y.2) =
        c.masked s y.1 prev N (c.mkHeader s y.1 prev N keys y.2).roots (c.dealTot s y.1 prev N keys y.2) ∧
      HdAgree c (rp c Fm Mk W CF CM Cw Pw) s y.1 prev N (c.mkHeader s y.1 prev N keys y.2).roots
        (c.masked s y.1 prev N (c.mkHeader s y.1 prev N keys y.2).roots (c.dealTot s y.1 prev N keys y.2))) :
    (rp c Fm Mk W CF CM Cw Pw).actDeal .none x s b keys N = c.actDeal .none x s b keys N := by
  have hd : ∀ d : Ctx K A P, d.asDealer .none = d := fun d => by simp [Ctx.asDealer, Faults.none]
  unfold Ctx.actDeal
  rw [hd, hd, live_rp, prevFor_rp, mkItem_rp, layout_rp, dealPt_rp]
  cases hy : c.live x s with
  | none => simp
  | some y =>
    cases hp : c.prevFor .none x s b with
    | none => simp
    | some prev =>
      obtain ⟨hM, hF⟩ := hD y prev hy hp
      have e := mkHeader_rp hM hF
      simp only [Option.bind_some, e]
      rfl

theorem actDeal_isSome (x : Proc P A) (s : Sid P A) (b : ℕ) (keys : List (List A)) (N : List ℕ) :
    ((rp c Fm Mk W CF CM Cw Pw).actDeal .none x s b keys N).isSome = (c.actDeal .none x s b keys N).isSome := by
  unfold Ctx.actDeal
  rw [live_rp, prevFor_rp]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.prevFor .none x s b with
    | none => rfl
    | some prev =>
      simp only [Option.bind_some]
      split_ifs <;> rfl

theorem actGood_untested {x : Proc P A} {s : Sid P A} {i : ℕ} {H : Header P A} (d : Ctx K A P)
    (h : ¬ ((∃ key item, x.frame s i (1, none, H.b, 0) = some (.deal H key item)) ∨
      Ctx.countedHere .none x s H.b i = some H)) : d.actGood .none x s i H = none := by
  unfold Ctx.actGood
  cases d.live x s with
  | none => rfl
  | some y =>
    cases hf : x.frame s i (1, none, H.b, 0) with
    | none => rfl
    | some pay =>
      cases pay with
      | deal H' key item =>
        have : ¬ (H = H' ∨ Ctx.countedHere .none x s H.b i = some H) := fun e =>
          h (e.imp (fun e : H = H' => ⟨key, item, by rw [hf, e]⟩) id)
        simp [this]
      | _ => rfl

theorem chkOn_rp {s : Sid P A} {pub : Pub P A} {st : Step} {j : ℕ} {dg : Digest P A} (hW : W dg = c.digestW dg)
    (pt : ℕ → Header P A → Val → A) :
    (rp c Fm Mk W CF CM Cw Pw).chkOn .none s pub st j dg pt = c.chkOn .none s pub st j dg pt := by
  simp only [Ctx.chkOn, Ctx.chkPoint, stepVals_rp, wires_rp, hW]
  rfl

theorem actCheck_rp {x : Proc P A} {s : Sid P A} {st : Step}
    (h : ∀ y pub dg, c.live x s = some y → c.mulOn .none x s st 1 = some pub → x.heldDigest s st = some dg →
      x.provedIn s st 1 = false → W dg = c.digestW dg ∧ ((c.shapeOn .none s pub).proved = true →
        CM s (c.shapeOn .none s pub) pub st y.1 dg (c.chkOn .none s pub st y.1 dg (c.myPt x s))
            (c.wires .none s pub (c.myPt x s)) =
          c.chkMasked s (c.shapeOn .none s pub) pub st y.1 dg (c.chkOn .none s pub st y.1 dg (c.myPt x s))
            (c.wires .none s pub (c.myPt x s)))) :
    (rp c Fm Mk W CF CM Cw Pw).actCheck .none x s st = c.actCheck .none x s st := by
  unfold Ctx.actCheck
  rw [live_rp, mulOn_rp]
  simp only [Opening.flag_off, Bool.false_eq_true, if_false, Bool.false_or]
  cases hy : c.live x s with
  | none => rfl
  | some y =>
    cases hp : c.mulOn .none x s st 1 with
    | none => rfl
    | some pub =>
      cases hd : x.heldDigest s st with
      | none => rfl
      | some dg =>
        cases hv : x.provedIn s st 1 with
        | true => rfl
        | false =>
          obtain ⟨hW, hM⟩ := h y pub dg hy hp hd hv
          have e : (rp c Fm Mk W CF CM Cw Pw).checkOn .none s pub st y.1 dg (c.myPt x s) =
              c.checkOn .none s pub st y.1 dg (c.myPt x s) := by
            simp only [Ctx.checkOn, Ctx.mkCheck, chkOn_rp hW, wires_rp, shapeOn_rp]
            split_ifs with hη
            · rw [hM hη]
            · rfl
          simp only [Option.bind_some, myPt_rp, e]

theorem actTake_rp {x : Proc P A} {s : Sid P A} {st : Step} {js : List ℕ}
    (h : ∀ dg, x.heldDigest s st = some dg → W dg = c.digestW dg) :
    (rp c Fm Mk W CF CM Cw Pw).actTake .none x s st js = c.actTake .none x s st js := by
  unfold Ctx.actTake
  rw [live_rp, mulOn_rp]
  simp only [Ctx.weighed, Opening.flag_off, Bool.false_eq_true, if_false]
  cases hd : x.heldDigest s st with
  | none => rfl
  | some dg =>
    simp only [Option.bind_some, h dg hd]
    rfl

theorem actEndsShow_rp {x : Proc P A} {s : Sid P A} {st : Step} {run j : ℕ}
    (h : run = 1 → ∀ pub pf, c.mulOn .none x s st 1 = some pub → x.heldProof s st 1 j = some pf →
      ∀ e, CF s (c.shapeOn .none s pub) pub st j pf e = c.chkForms s (c.shapeOn .none s pub) pub st j pf e) :
    (rp c Fm Mk W CF CM Cw Pw).actEndsShow .none x s st run j = c.actEndsShow .none x s st run j := by
  unfold Ctx.actEndsShow
  rw [live_rp, mulOn_rp]
  simp only [Opening.flag_off, Bool.false_eq_true, if_false]
  cases hp : c.mulOn .none x s st run with
  | none => rfl
  | some pub =>
    cases hf : x.heldProof s st run j with
    | none => rfl
    | some pf =>
      have e : (rp c Fm Mk W CF CM Cw Pw).endsOn .none s pub st run j pf (c.myPt x s) =
          c.endsOn .none s pub st run j pf (c.myPt x s) := by
        by_cases h1 : run = 1
        · subst h1
          simp only [Ctx.endsOn, if_true, Ctx.chkEnds, wires_rp, shapeOn_rp, h rfl pub pf hp hf]
        · simp only [Ctx.endsOn, h1, if_false, wires_rp]
          rfl
      simp only [Option.bind_some, myPt_rp, e]

theorem actCalc_rp (au : P → Signed P A → Bool) (x : Proc P A) (a : Calc P A) (h1 : ∀ s st, a ≠ .check s st)
    (h2 : ∀ s st js, a ≠ .take s st js) (h3 : ∀ s st run j, a ≠ .endsShow s st run j) :
    (rp c Fm Mk W CF CM Cw Pw).actCalc .none au x a = c.actCalc .none au x a := by
  cases a with
  | check s st => exact absurd rfl (h1 s st)
  | take s st js => exact absurd rfl (h2 s st js)
  | endsShow s st run j => exact absurd rfl (h3 s st run j)
  | _ =>
    simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec, Ctx.actPart,
      Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actFallback, Ctx.actMulSend, Ctx.actProofEcho,
      Ctx.actProofHold, Ctx.actEndsDec, Ctx.actMulKing, gate_rp, mulOn_rp, decodes_rp, stepVals_rp, stepPt_rp,
      listLen_rp, colsOn_rp, masksOn_rp, wires_rp, live_rp] <;> rfl

theorem actOut_rp (au : P → Signed P A → Bool) (x : Proc P A) (a : OutAct P A) :
    (rp c Fm Mk W CF CM Cw Pw).actOut .none au x a = c.actOut .none au x a := by
  cases a <;> simp only [Ctx.actOut, Ctx.actGive, gate_rp, giveVals_rp, stepPt_rp] <;> rfl

theorem step_rp (σ : State P A) (a : Act P A) (h : ∀ pid b, a ≠ .loc pid b) :
    (rp c Fm Mk W CF CM Cw Pw).step .none a σ = c.step .none a σ := by
  cases a with
  | loc pid b => exact absurd rfl (h pid b)
  | _ => rfl
end Gyre.Async.Base.Luck
