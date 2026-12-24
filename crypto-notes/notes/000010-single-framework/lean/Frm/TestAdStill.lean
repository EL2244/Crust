import Frm.TestProg
import Frm.AdStill
/-! Tests of the reduction from adaptive corruptions to the ideal execution with no corrupt party. -/
namespace Frm.Test.AdStill
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ad

/-- The reduction on top of the ideal execution with no corrupt party. The second interface calls this execution directly. -/
noncomputable def over (once : Bool) : Res (QA Nat Nat Nat Nat Unit) (AA Nat Nat Nat Nat Nat Nat) (IA Nat Nat Nat Nat Unit) (IC Nat Nat Nat Nat Nat Nat) :=
  let I := ideal (prg once) (Ad.pol pol.ok []) 77 [7] still
  ⟨_, I.init.map ({}, ·), wrap (Ad.still (prg once) pol.ok (·.length ≤ 2)) I.sys.step, fun s a => (I.adv s.2 a).map fun r => (r.1, (s.1, r.2))⟩
abbrev Line := (QA Nat Nat Nat Nat Unit ⊕ IA Nat Nat Nat Nat Unit) × Option (AA Nat Nat Nat Nat Nat Nat ⊕ IC Nat Nat Nat Nat Nat Nat)
abbrev approve (i m : Nat) : Line := hon (.inl (.inl (.approve (i, m, none)))) (.inl (.inl .unit))
abbrev corrupt (i : Nat) : Line := hon (.inl (.inr i)) (.inl (.inr ()))
abbrev net (q : EA Nat Nat Nat) (a : EC Nat Nat Nat Nat) : Line := hon (.inr (.inl (.inl q))) (.inr (.inl (.inl a)))
abbrev below (l : List (Nat × Nat)) : Line := adv (.inl .appr) (.inl (.appr (l.map fun x => (x.1, x.2, none))))

local macro "runs" : tactic => `(tactic| steps [over, Ad.still, pass, lf, upc, pubsP, approveAll, TS.Ready, Ad.pol, mem, ideal, exec, oracle, lazy, look, E_one,
  Test.still, Test.pol, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Pol.Signed, Pol.Gate, Approved, and_or_left, exists_or])

/-- Approvals of corrupted parties are shown to the adversary and not passed on. The corrupted parties approve the input when a one-time slot binds. -/
theorem still_once : Says (over true)
    [approve 3 8, corrupt 4, approve 4 6, net .appr (.appr [(4, 6, none), (3, 8, none)]), below [(3, 8)], net (.hold 3 0) (.pub (some 1)),
     net (.hold 3 1) (.pub (some 2)), net (.bind 1 8) (.bit false), below [(3, 8)], corrupt 9, hon (.inr (.inr ())) (.inr (.inr [9, 4])),
     (.inl (.inl (.inr 3)), none), net (.bind 1 6) (.bit false), below [(3, 8)], hon (.inl (.inl (.key 3))) (.inl (.inl (.key (some 1)))),
     net (.bind 1 8) (.bit true), below [(4, 8), (9, 8), (3, 8)], net (.opn 1 8) (.val (some 10)), hon (.inl (.inl (.hash 2))) (.inl (.inl (.y 7))),
     hon (.inr (.inl (.inr (.inl ())))) (.inr (.inl (.inr (.inl 0))))] := by runs

/-- No approval is added if only a corrupted party holds all records of the slot, or if the slot has no set. -/
theorem still_refuses : Says (over true)
    [approve 3 8, corrupt 4, corrupt 9, net (.hold 4 0) (.pub (some 1)), net (.hold 4 1) (.pub (some 2)), net (.hold 1 0) (.pub (some 1)),
     net (.hold 1 1) (.pub none), net (.hold 3 1) (.pub (some 2)), net (.bind 1 8) (.bit false), net (.hold 6 0) (.pub (some 1)),
     net (.hold 6 5) (.pub (some 6)), net (.bind 5 8) (.bit false), below [(3, 8)], net (.hold 3 0) (.pub (some 1)), net (.bind 1 8) (.bit true)] := by runs

/-- A reusable slot needs the approval of a party that is honest at that time, and the corrupted parties add none. -/
theorem still_many : Says (over false)
    [approve 3 8, approve 4 6, corrupt 4, net (.hold 3 0) (.pub (some 1)), net (.hold 3 1) (.pub (some 2)), net (.bind 1 6) (.bit false),
     net (.bind 1 8) (.bit true), below [(4, 6), (3, 8)]] := by runs

/-- The reduction starts with no corrupted party and returns the output of the adversary. -/
theorem toStill_run (G) : ((toStill (prg true) pol.ok (·.length ≤ 1) (script [.inr (.inr ()), .inl (.inr 4), .inr (.inr ())])).out
    (ideal (prg true) (Ad.pol pol.ok []) 77 [7] still).sys).E G = G [.inr (.inr []), .inl (.inr ()), .inr (.inr [4])] := by
  unfolds [toStill, Ad.still, ideal, exec, oracle, Test.still]

end Frm.Test.AdStill
