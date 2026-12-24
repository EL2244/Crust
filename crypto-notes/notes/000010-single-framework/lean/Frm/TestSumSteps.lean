import Frm.TestProg
import Frm.SumSim
/-! Tests of sums and reports: the box for sums, the parties, the ideal execution with reports and the simulators between them. -/
namespace Frm.Test.SumSteps
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sum

/-- A sum is refused as an opening is, no party gets it, and the adversary sees it when all honest members asked and the claims hold. -/
theorem gbox_run :
    let x (W : List Nat) (c : Nat) (gate : Bool) : GReq Nat Nat Nat Nat := ⟨⟨0, W, [1], (· 1)⟩, [((· 1), c)], gate⟩
    Says ((gbox par (·.r.W.length = 2)).on still)
      [hon (.inr (9, x [3, 9] 13 true)) (.bit false), hon (.inr (4, x [3, 9] 13 true)) (.bit false), hon (.inr (3, x [3] 13 true)) (.bit false),
       hon (.inr (1, x [1, 9] 13 true)) (.bit false), adv (.inl (.inr (.look (x [3, 9] 13 true)))) (.inl (.inr (.val none))),
       hon (.inr (3, x [3, 9] 13 true)) (.bit true), hon (.inr (3, x [3, 9] 14 true)) (.bit true), hon (.inr (3, x [3, 9] 14 false)) (.bit true),
       adv (.inl (.inr (.look (x [3, 9] 13 true)))) (.inl (.inr (.val (some 13)))), adv (.inl (.inr (.look (x [3, 9] 14 true)))) (.inl (.inr (.val none))),
       adv (.inl (.inr (.look (x [3, 9] 14 false)))) (.inl (.inr (.val (some 13))))] := by
  steps [gbox, GReq.Ok, AllAsked, Holds, par, still, readAll, read1, Cache.keep, Cache.val]

/-- Slot a opens the key plus H, record a plus the first report, the key plus the second report, and record a if the first report is below 20. -/
def Γ : Prg Nat Nat Nat Nat Nat Nat Nat Nat where
  once := true
  G a := [0, a]
  W _ _ := some [3, 4, 9]
  next a _ m vs := match vs with
    | [] => .ask m fun y => .ret (some fun v => v 0 + y)
    | [x] => .ret (some fun v => v a + x)
    | [_, y] => .ret (some fun v => v 0 + y)
    | [x, _, _] => .ret (if x < 20 then some (· a) else none)
    | _ => .ret none
  o0 := 55
def kind (n : Nat) : Kind := if n = 2 then .silent else if n = 4 then .gated else .sum

abbrev Line := (SH Nat Nat Nat ⊕ TI Nat Nat Nat Nat Nat Unit) × Option (SB Nat Nat ⊕ EC Nat Nat Nat Nat ⊕ Nat ⊕ Nat)
abbrev opens (o : Option Nat) : Line := adv (.inl (.opn 1)) (.inl (.val o))
abbrev reports (v : Nat) (b : Bool := true) : Line := adv (.inl (.ext 1 v)) (.inl (.bit b))
def start : List Line :=
  [hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit, adv (.inl (.bind 1 8)) (.inl (.bit false)), reports 0 false,
   adv (.inl (.hold 3 0)) (.inl (.pub (some 1))), adv (.inl (.hold 3 1)) (.inl (.pub (some 2))), adv (.inl (.bind 1 6)) (.inl (.bit false)), opens none,
   adv (.inl (.bind 1 8)) (.inl (.bit true)), opens (some 10)]
def truthful : List Line := start ++
  [opens (some 10), reports 10, opens none, reports 23, opens (some 26), reports 26, opens (some 13), reports 13, opens none, reports 0 false]
def lying (y : Nat) : List Line := start ++ [reports 11, opens none, reports 24, opens (some y), opens (some y), reports y, opens none]
local macro "runs" : tactic => `(tactic| steps [start, truthful, lying, List.cons_append, List.nil_append, steered, texec, shown, vals, simT, truth, pubsP,
  Simu.on, ideal, exec, oracle, lazy, look, E_one, still, pol, Γ, kind, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Pol.Signed,
  Pol.Gate, Approved])

/-- Under true reports sums and conditional steps show their values and claimed steps nothing. After a false report a sum shows the value on
the reports, or a fresh value that it keeps, and a conditional step shows nothing. -/
theorem reports_run : Says (steered Γ kind (some (.pure 99)) pol 77 [7] still) truthful ∧ Says (steered Γ kind none pol 77 [7] still) (lying 27) ∧
    Says (steered Γ kind (some (.pure 99)) pol 77 [7] still) (lying 99) := by
  refine ⟨?_, ?_, ?_⟩ <;> runs

/-- The simulator over the execution without reports gives the answers of the execution with fresh values. -/
theorem reports_sim : let R := (simT Γ kind (.pure 99) Unit Nat).on (ideal Γ pol 77 [7] still); Says R truthful ∧ Says R (lying 99) := by
  constructor <;> runs

abbrev Rq := GReq Nat (Lab Nat Nat) Nat Nat
/-- The requests of slot 1 on the input 8 under the reports 10, 23 and 26. -/
def x1 : Rq := ⟨⟨(1, 8, 1), [3, 4, 9], [0, 1], fun v => v 0 + 7⟩, [], false⟩
def x3 : Rq := ⟨⟨(1, 8, 3), [3, 4, 9], [0, 1], fun v => v 0 + 23⟩, [(fun v => v 0 + 7, 10), (fun v => v 1 + 10, 23)], false⟩
def x4 : Rq := ⟨⟨(1, 8, 4), [3, 4, 9], [0, 1], (· 1)⟩, x3.chk ++ [(fun v => v 0 + 23, 26)], true⟩
abbrev Line' := (SH Nat Nat Nat ⊕ (Nat × Sum.Act Nat Nat Nat) ⊕ ((BN Nat (Lab Nat Nat) Nat Nat ⊕ GN Nat (Lab Nat Nat) Nat Nat) ⊕ Unit) ⊕ Nat) ×
  Option (SB Nat Nat ⊕ Unit ⊕ ((BD Nat (Lab Nat Nat) Nat Nat ⊕ GD Nat (Lab Nat Nat) Nat Nat) ⊕ Nat) ⊕ Nat)
abbrev wake (i : Nat) (x : Sum.Act Nat Nat Nat) : Line' := adv (.inl (i, x)) (.inl ())
abbrev sees (x : Rq) (o : Option Nat) : Line' := adv (.inr (.inl (.inl (.inr (.look x))))) (.inr (.inl (.inl (.inr (.val o)))))
def session : List Line' :=
  [hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit, wake 3 (.begin 1 8), sees x1 none, wake 4 (.begin 1 8), sees x1 (some 10),
   adv (.inr (.inl (.inl (.inr .log)))) (.inr (.inl (.inl (.inr (.log [(4, x1), (3, x1)]))))),
   adv (.inr (.inl (.inl (.inl .log)))) (.inr (.inl (.inl (.inl (.log []))))), adv (.inr (.inl (.inl (.inl (.allow 3 x1.r))))) (.inr (.inl (.inl (.inl (.bit false))))),
   wake 3 (.report 1 10), wake 3 (.report 1 23), wake 3 (.report 1 26), wake 4 (.report 1 10), wake 4 (.report 1 23), wake 4 (.report 1 26),
   sees x4 (some 13), sees x4 (some 13), wake 3 (.report 1 13), sees x3 (some 26), sees x1 (some 10)]
local macro "runs'" : tactic => `(tactic| steps [session, x1, x3, x4, schemeS, runS, Sum.party, Sum.infos, Sum.advance, Sum.req, gbox, box, GReq.Ok, AllAsked,
  Holds, simS, Sum.impl, Sum.hold, Sum.holdAll, lookS, bindT, Sum.sync, opnT, and_or_left, or_and_right, exists_or, Simu.on, steered, texec, shown, vals, exec, oracle, lazy, look, E_one, still, pol, par, Γ, kind,
  readAll, read1, Cache.keep, Cache.val, pubs, ESt.Ready, BSt.Asked, HP.prog, Pol.Signed, Pol.Gate, Approved])

/-- The parties ask for each step that is not only claimed, with the reports as claims. -/
theorem parties_run : Says (schemeS Γ kind pol [7] ((gbox par fun _ => True).on still)) session := by runs'
/-- The simulator passes reports on when a later step is looked at, and answers for earlier steps from what it saw. -/
theorem parties_sim : Says ((simS Γ kind pol par (fun _ => True) Unit Nat).on (steered Γ kind none pol 77 [7] still)) session := by runs'

/-- The simulator makes no call for a corrupt party: the source has not been read. -/
theorem sim_idle : Says ((simS Γ kind pol par (fun _ => True) Unit Nat).on (steered Γ kind none pol 77 [7] drift))
    [wake 9 (.begin 1 8), adv (.inr (.inl (.inr ()))) (.inr (.inl (.inr 0)))] := by
  steps [simS, Simu.on, steered, texec, oracle, drift, pol]

/-- The simulator calls bind for a slot only if it has not done so before. -/
theorem bind_once :
    let calls (skip : Bool) := ((bindT (Pt := Nat) (Pb := Nat) (O := Nat) (HX := Nat) (HY := Nat) (A := Unit) (C := Nat) skip 1 8).run
      (fun n _ => .pure (.inl (.bit true), n + 1)) 0).atoms
    calls true = [(((), 0), 1)] ∧ calls false = [(((), 1), 1)] := by
  decide +kernel

/-- It takes every request for a sum and tells the adversary who made one. -/
def spy : Res (GH Nat (Lab Nat Nat) Nat Nat) (BB Nat Nat) Unit (List Nat) :=
  ⟨List Nat, .pure [], fun l q => .pure (match q with | .inr x => (.bit true, x.1 :: l) | _ => (.pub (some 0), l)), fun l _ => .pure (l, l)⟩
/-- A corrupt party runs no code. -/
theorem corrupt_idle : Says (schemeS Γ kind pol [7] spy)
    [hon (.approve (9, 8, none)) .unit, hon (.approve (3, 8, none)) .unit, adv (.inl (9, .begin 1 8)) (.inl ()), adv (.inl (3, .begin 1 8)) (.inl ()),
     adv (.inr (.inl ())) (.inr (.inl [3]))] := by
  steps [schemeS, runS, Sum.party, Sum.infos, Sum.advance, vals, spy, oracle, lazy, look, E_one, pol, Γ, kind, HP.prog, Approved]

/-- In the simulator a request is logged if the box would take it and the party holds all records. -/
theorem impl_run (G : List Bool × List Nat → Rat) :
    let x (W R : List Nat) : Rq := ⟨⟨(1, 8, 1), W, R, (· 0)⟩, [], false⟩
    let T := (script [.inl (.inr (9, x [3, 9] [0])), .inl (.inr (4, x [3, 9] [0])), .inl (.inr (3, x [3] [0])), .inl (.inr (3, x [3, 9] [0, 0, 0])),
      .inl (.inr (3, x [3, 9] [3, 0])), .inl (.inr (3, x [3, 9] [0, 1]))]).via (Sum.impl par (·.r.W.length = 2)) []
    ((inR T).out (steered Γ kind none pol 77 [7] still).sys).E
      (fun r => G (r.1.map fun a => match a with | .inl (.bit b) => b | _ => true, r.2.map (·.1))) = G ([false, false, false, false, false, true], [3]) := by
  unfolds [Sum.impl, Sum.hold, Sum.holdAll, GReq.Ok, par, steered, texec, exec, oracle, still, read1, Cache.keep]

end Frm.Test.SumSteps
