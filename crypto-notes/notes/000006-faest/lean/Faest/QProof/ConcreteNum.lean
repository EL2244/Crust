import Faest.QProof.ConcreteA
import Faest.QProof.QSanityNum
import Faest.Spec.QSUF
/-! The numbers of the rows. -/
namespace Faest
open Ctx

def ccE (suf : Bool) (C : Ctx) (h : Tag → Nat) (qs : Nat) : Rat :=
  if suf then C.qEpsFSSuf rtUp h qs + (1 + 2 * C.P.lam * C.P.L * C.D * qs : Nat) / 2 ^ C.P.lam
  else C.qEpsFS rtUp h qs

def ccW (suf : Bool) (C : Ctx) (r : QRow) (mode : TreeMode) (q : Nat) (h := qBudget q (2 ^ r.lqs)) : Rat :=
  let a := r.adv r.lf C.P.lam q
  ccOmega C rtUp h (2 ^ r.lqs) mode r.eta (r.g C.P.lam) (r.adv (if r.prp then 4 else r.lf) C.P.lam q) a
    (ccE suf C h (2 ^ r.lqs) + if C.P.em then a else C.qEpsAmb rtUp h (2 ^ r.lqs))
def ccF (C : Ctx) (r : QRow) (mode : TreeMode) (q : Nat) (h := qBudget q (2 ^ r.lqs)) : Rat :=
  ccOmega C rtUp h (2 ^ r.lqs) mode r.eta (r.g C.P.lam) (r.adv (if r.prp then 4 else r.lf) C.P.lam q)
    (r.adv r.lf C.P.lam q) 0

/-- The bound of the row is at most its target, for the queries `h`, of which `q` to `H₃`. -/
def ccOK (suf : Bool) (C : Ctx) (r : QRow) (mode : TreeMode) (q : Nat) (h := qBudget q (2 ^ r.lqs)) : Bool :=
  let l := C.P.lam
  let c := C.qEpsColl rtUp h (2 ^ r.lqs)
  let W := ccW suf C r mode q h
  decide (0 ≤ r.eta ∧ r.eta ≤ 1 / 8) &&
  (!r.prp || decide (C.P.tau * 2 ^ r.lqs * C.muBlocks ^ 2 < 2 ^ 128 ∧ (C.P.tau * 2 ^ r.lqs : Nat) * r.eta < 1)) &&
  match r.game with
  | .rand => decide (c + (W + 2 * (q : Rat) * rtUp ((2 ^ r.lqs : Nat) / 2 ^ l) * 1) ^ 2 ≤ r.target l) ||
      decide (c + (W + 2 * (q : Rat) * rtUp ((2 ^ r.lqs : Nat) / 2 ^ l) * ccF C r mode q h) ^ 2 ≤ r.target l)
  | .det => decide (c + (W + rtUp q * ccF C r mode q h) ^ 2 ≤ r.target l)
  | .once => decide (c + (W + 2 * (q : Rat) * rtUp ((1 : Nat) / 2 ^ l) * 1) ^ 2 ≤ r.target l) &&
      decide (c + (W + 2 * (q : Rat) * rtUp (1 / 2 ^ l) * 1) ^ 2 ≤ r.target l)

def ccAll (suf : Bool) (s : ParamSet) : Bool :=
  let C := faest s (tab0 _) false
  qRows.all fun r => match r.logQ C.P.lam with
    | none => true
    | some e => if r.prp then ccOK suf C r .prp (2 ^ e) else ccOK suf C r .tree (2 ^ e) && ccOK suf C r .mu (2 ^ e)

theorem ccAll_euf (s : ParamSet) : ccAll false s = true := by cases s <;> decide +kernel
theorem ccAll_suf (s : ParamSet) : ccAll true s = true := by cases s <;> decide +kernel

theorem cc_ok (suf : Bool) {r : QRow} (hr : r ∈ qRows) (s T b) {mode : TreeMode} (hm : mode = .prp ↔ r.prp = true) {e}
    (he : r.logQ (faest s T b).P.lam = some e) : ccOK suf (faest s T b) r mode (2 ^ e) = true := by
  have h : ccAll suf s = true := by cases suf; exact ccAll_euf s; exact ccAll_suf s
  have h1 := List.all_eq_true.1 h r hr
  have he' : r.logQ (faest s (tab0 _) false).P.lam = some e := he
  simp only [he'] at h1
  show ccOK suf (faest s (tab0 _) false) r mode (2 ^ e) = true
  cases hp : r.prp <;> cases mode <;> simp_all

end Faest
