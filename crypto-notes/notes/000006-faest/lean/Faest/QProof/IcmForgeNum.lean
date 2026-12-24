import Faest.QProof.IcmForgeOmega
import Faest.QProof.ConcreteNum
/-! The numbers of the rows. -/
namespace Faest.QI.Forge
open Ctx

def muV (C : Ctx) (q qs : Nat) : Rat := C.qidealMu q (q * q + C.work 0 qs + (qs + 2) * C.W + qs * C.W)
def injV (C : Ctx) (q qs : Nat) : Rat :=
  1.001 * ((1 + 1) * (1.1 * C.P.L + (nblk (2 * C.P.lam) : Nat) * (q * q + C.work 0 qs + (qs + 3) * C.W : Nat)) +
    (1 + 1 / 1) * (4 * q * q * (nblk (2 * C.P.lam) : Nat))) / 2 ^ C.P.lam

def om (C : Ctx) (r : QRow) (q qs : Nat) (ε : Rat) : Rat :=
  omega C rtUp (qBudget q qs) qs r.eta (2 ^ 20 / 2 ^ C.P.lam) (1 + 1 / 2 ^ 10) (muV C q qs) (r.adv r.lf C.P.lam q) ε
    (1 / 2 ^ C.P.lam)
def omW (suf : Bool) (C : Ctx) (r : QRow) (q qs : Nat) : Rat :=
  om C r q qs (ccE suf C (qBudget q qs) qs + if C.P.em then injV C q qs else C.qEpsAmb rtUp (qBudget q qs) qs)

def val (suf : Bool) (C : Ctx) (r : QRow) (q qs : Nat) : Rat :=
  let l := C.P.lam
  let W := omW suf C r q qs
  C.qEpsColl rtUp (qBudget q qs) qs + match r.game with
  | .rand => min ((W + 2 * (q : Rat) * rtUp (qs / 2 ^ l) * 1) ^ 2)
      ((W + 2 * (q : Rat) * rtUp (qs / 2 ^ l) * om C r q qs 0) ^ 2)
  | .det => (W + rtUp q * om C r q qs 0) ^ 2
  | .once => max ((W + 2 * (q : Rat) * rtUp ((1 : Nat) / 2 ^ l) * 1) ^ 2) ((W + 2 * (q : Rat) * rtUp (1 / 2 ^ l) * 1) ^ 2)

def allOK (suf : Bool) (s : ParamSet) : Bool :=
  let C := faest s (tab0 _) false
  qRows.all fun r => r.prp || decide ((0 ≤ r.eta ∧ r.eta ≤ 1 / 8) ∧ 2 ^ r.lqs ≤ 2 ^ 64) && match r.logQ C.P.lam with
    | none => true
    | some e => decide (val suf C r (2 ^ e) (2 ^ r.lqs) ≤ r.target C.P.lam)

theorem all_euf (s : ParamSet) : allOK false s = true := by cases s <;> decide +kernel
theorem all_suf (s : ParamSet) : allOK true s = true := by cases s <;> decide +kernel

theorem row_ok (suf : Bool) {r : QRow} (hr : r ∈ qRows) (hp : r.prp = false) (s T b) {e} (he : r.logQ (faest s T b).P.lam = some e) :
    ((0 ≤ r.eta ∧ r.eta ≤ 1 / 8) ∧ 2 ^ r.lqs ≤ 2 ^ 64) ∧
      val suf (faest s T b) r (2 ^ e) (2 ^ r.lqs) ≤ r.target (faest s T b).P.lam := by
  have h : allOK suf s = true := by cases suf; exact all_euf s; exact all_suf s
  have h1 := List.all_eq_true.1 h r hr
  have he' : r.logQ (faest s (tab0 _) false).P.lam = some e := he
  simp only [hp, Bool.false_or, he', Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

end Faest.QI.Forge
