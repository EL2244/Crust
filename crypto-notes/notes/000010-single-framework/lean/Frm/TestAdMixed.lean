import Frm.TestProg
import Frm.AdVBox
import Frm.AdWMixBox
/-! Tests of verified sums mixed with openings on one source. -/
namespace Frm.Test.AdMixed
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad

/-- The value logged for a request, and the values looked up for a list of requests. A value that does not show stops the program. -/
theorem values_read (G) :
    let r (l : Nat) := req l [3, 4, 9] [1]
    let T (l : List (Nat × Req Nat Nat Nat Nat)) : Prog (BH Nat Nat Nat Nat ⊕ VN Nat Nat Nat Nat ⊕ Unit) (BB Nat Nat ⊕ VD Nat Nat Nat Nat ⊕ Nat) _ :=
      .ask (.inl (.opn 3 (r 1))) fun _ => .ask (.inl (.opn 3 (r 0))) fun _ => inR (W.looks l)
    (pick [(3, r 0, 5), (4, r 1, 6)] (r 1) = some 6 ∧ pick [(3, r 0, 5)] (r 1) = none) ∧
      ((T [(3, r 1), (4, r 1)]).out ((W.mbox (· == 0) par).on drift).sys).E G = G [(3, r 1, 7710), (4, r 1, 7710)] ∧
      ((T [(3, r 1), (3, r 0)]).out ((W.mbox (· == 0) par).on drift).sys).E G = 0 := by
  unfolds [Prog.fail, pick, W.looks, W.mbox, W.Shown, All, ↓List.forall_mem_cons, box, drift, Test.par, req, readAll, read1, Cache.keep, Cache.val]

/-- The first step is a sum and the others are openings. The second value shows after the request of one party. -/
abbrev mixed : List ((SH Nat Nat Nat ⊕ (Nat × Act Nat Nat) ⊕ (VN Nat (Lab Nat Nat) Nat Nat ⊕ Unit) ⊕ Nat) ×
    Option (SB Nat Nat ⊕ Unit ⊕ (VD Nat (Lab Nat Nat) Nat Nat ⊕ Nat) ⊕ Nat)) :=
  let wake (i : Nat) (x : Act Nat Nat) := adv (.inl (i, x)) (.inl ())
  let low (q : VN Nat (Lab Nat Nat) Nat Nat) (a : VD Nat (Lab Nat Nat) Nat Nat) := adv (.inr (.inl (.inl q))) (.inr (.inl (.inl a)))
  [hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit, wake 3 (.begin 1 8), low (.look (r1 8)) (.val none), wake 4 (.begin 1 8),
   low (.look (r1 8)) (.val (some 10)), low (.allow 3 (r1 8)) (.bit true), low (.look (r2 8)) (.val none), wake 3 (.next 1 8),
   low (.look (r2 8)) (.val (some 108)), low (.look (r2 8)) (.val (some 108)), low (.allow 3 (r2 8)) (.bit false)]

/-- The protocol on sums mixed with openings, and its simulator on the ideal execution, give the answers of this session. -/
theorem mixed_run : Says (W.scheme (prg true) pol [7] ((W.mbox (·.2.2 == 1) par).on still)) mixed ∧
    Says ((W.simMix (·.2.2 == 1) (prg true) pol par Unit Nat).on (ideal (prg true) pol 77 [7] still)) mixed := by
  constructor <;> steps [mixed, W.scheme, W.run, W.party, W.pstep, Run.nmOf, W.mbox, W.Shown, vbox, All, ↓List.forall_mem_cons, Frm.run, box, readAll, BSt.Asked,
    Simu.on, W.simMix, W.simRun, W.impl, Run.nameR, value, hold, holdAll, SBox.Asked, ideal, exec, pubs, ESt.Ready, Pol.Signed, Pol.Gate, and_or_left,
    exists_or, infos, opn, advance, oracle, Test.still, Test.pol, Test.par, prg, read1, lazy, look, E_one, Cache.keep, Cache.val, Prg.name, Approved,
    HP.prog, r1, r2]

end Frm.Test.AdMixed
