import Frm.TestProg
import Frm.AdDef
/-! Runs of the parties' protocol with adaptive corruptions, and of its simulator on the ideal execution. -/
namespace Frm.Test.AdRun
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad
variable {N D : Type}

abbrev Line (N D : Type) := ((SH Nat Nat Nat ⊕ Nat) ⊕ ((Nat × Act Nat Nat) ⊕ Nat) ⊕ ((N ⊕ Unit) ⊕ Unit) ⊕ Nat) ×
  Option ((SB Nat Nat ⊕ Unit) ⊕ (Unit ⊕ Option (Late.Phs Nat Nat Nat Nat Nat Nat)) ⊕ ((D ⊕ Nat) ⊕ List Nat) ⊕ Nat)
abbrev approve (i m : Nat) : Line N D := hon (.inl (.approve (i, m, none))) (.inl .unit)
abbrev corrupt (i : Nat) : Line N D := hon (.inr i) (.inr ())
abbrev wake (i : Nat) (x : Act Nat Nat) : Line N D := adv (.inl (.inl (i, x))) (.inl (.inl ()))
abbrev sees (i : Nat) (o : Option (Late.Phs Nat Nat Nat Nat Nat Nat)) : Line N D := adv (.inl (.inr i)) (.inl (.inr o))
abbrev low (n : N) (d : D) : Line N D := adv (.inr (.inl (.inl (.inl n)))) (.inr (.inl (.inl (.inl d))))
/-- Calls that pass through to the layer below, the source and H. -/
abbrev passes : List (Line N D) :=
  [corrupt 5, corrupt 7, adv (.inr (.inl (.inr ()))) (.inr (.inl (.inr [7, 5]))), adv (.inr (.inl (.inl (.inr ())))) (.inr (.inl (.inl (.inr 0)))),
   adv (.inr (.inr 2)) (.inr (.inr 7)), hon (.inl (.hash 2)) (.inl (.y 7)), hon (.inl (.key 0)) (.inl (.key none)),
   hon (.inl (.key 3)) (.inl (.key (some 1))), (.inl (.inr 3), none)]
abbrev fit (n : Nat) (c : List Nat) : Prop := c.length ≤ n

/-- A session with echo in which party 4 is corrupted after its first step. -/
noncomputable abbrev echoed : List (Line (BN Nat (Lab Nat Nat) Nat Nat) (BD Nat (Lab Nat Nat) Nat Nat)) :=
  [approve 3 8, approve 4 8, approve 9 8, wake 3 (.begin 1 8), wake 4 (.begin 1 8), sees 4 none, corrupt 9, sees 9 (some fun _ => .idle),
   wake 9 (.begin 1 8), low (.allow 4 (r0 8)) (.bit true), low (.allow 3 (r0 8)) (.bit true), corrupt 4,
   sees 4 (some (put (fun _ => .idle) (1, none) (.wait [1, 2] 8 [] (r0 8)))), sees 3 none, wake 4 (.next 1 8), wake 3 (.next 1 8),
   low (.allow 3 (r1 8)) (.bit true), wake 3 (.next 1 8), low .log (.log [(3, r2 8, 108), (3, r1 8, 10), (4, r0 8, 55), (3, r0 8, 55)])]

local macro "runs" : tactic => `(tactic| steps [schemeA, runA, up, boxA, Frm.run, party, box, readAll, BSt.Asked, Simu.on, simA, simAt, Ad.ans, simRun, impl, logged,
    value, hold, holdAll, SBox.Asked, idealA, ideal, exec, pubs, ESt.Ready, Pol.Signed, Pol.Gate, and_or_left, exists_or, Fam.dyn, Ad.pol, Ad.par, mem, infos, opn, advance, oracle, Test.still, Test.pol, Test.par, prg, read1, lazy, look, E_one, Cache.keep,
    Cache.val, Prg.name, Approved, HP.prog, r0, r1, r2, r3, put_twice, put_id])

/-- A corrupted party runs no more code and the adversary reads its sessions, while the sessions of honest parties stay hidden. -/
theorem schemeA_run : Says (schemeA (prg true) pol.ok [7] (boxA (fit 2) par still)) echoed := by runs

/-- The simulator on the ideal execution gives the answers of the same session. -/
theorem simA_run : Says ((simA (prg true) pol.ok par Unit Nat).on (idealA (prg true) pol.ok (fit 2) 77 [7] still)) echoed := by runs

/-- Corruptions, calls of the source and of H, and requests for the key pass through the protocol and the simulator. -/
theorem schemeA_passes : Says (schemeA (prg true) pol.ok [7] (boxA (fit 2) par still)) passes ∧
    Says ((simA (prg true) pol.ok par Unit Nat).on (idealA (prg true) pol.ok (fit 2) 77 [7] still)) passes := by
  constructor <;> runs

end Frm.Test.AdRun
