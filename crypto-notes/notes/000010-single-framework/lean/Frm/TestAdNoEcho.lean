import Frm.TestProg
import Frm.AdWMix
/-! Runs of the protocol with no echo on verified sums, and of its simulators on the ideal execution. -/
namespace Frm.Test.AdNoEcho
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
abbrev Lines := List (Line (VN Nat (Lab Nat Nat) Nat Nat) (VD Nat (Lab Nat Nat) Nat Nat))
noncomputable abbrev real (n : Nat) := W.schemeA (prg true) pol.ok [7] (vboxA (fit n) par still)
noncomputable abbrev simulated (n : Nat) := (W.simA (prg true) pol.ok par Unit Nat).on (idealA (prg true) pol.ok (fit n) 77 [7] still)

local macro "runs" : tactic => `(tactic| steps [real, simulated, W.schemeA, W.runA, W.run, W.party, W.pstep, Run.nmOf, up, vboxA, vbox, All, ↓List.forall_mem_cons, Frm.run, box,
    readAll, BSt.Asked, Simu.on, W.simA, W.simAt, W.ans, W.simRun, W.impl, Run.nameR, W.scheme, W.mbox, W.simMix, W.Shown,
    value, hold, holdAll, SBox.Asked, idealA, ideal, exec, pubs, ESt.Ready, Pol.Signed, Pol.Gate, and_or_left, exists_or, Fam.dyn, Ad.pol, Ad.par, mem, infos, opn, advance, oracle, Test.still, Test.pol, Test.par, prg, read1, lazy, look, E_one, Cache.keep,
    Cache.val, Prg.name, Approved, HP.prog, r0, r1, r2, r3, put_twice, put_id])

/-- Calls of begin with no approval, from outside the set, for a slot with no set or a set that is not allowed, or without the records. -/
abbrev refused : Lines :=
  [wake 3 (.begin 1 8), wake 3 (.next 1 8), approve 3 8, approve 4 8, approve 6 8, wake 6 (.begin 1 8), wake 6 (.begin 5 8), wake 4 (.begin 2 8),
   wake 3 (.begin 3 8), low .log (.log []), corrupt 3, corrupt 4, corrupt 6, sees 3 (some fun _ => .idle), sees 4 (some fun _ => .idle),
   sees 6 (some fun _ => .idle)]
/-- The first sum of a session, in which party 4 is corrupted after its first step. -/
noncomputable abbrev first : Lines :=
  [approve 3 8, approve 3 6, approve 4 8, approve 9 8, wake 3 (.begin 1 8), wake 3 (.begin 1 6), wake 3 (.next 1 8), low (.look (r1 8)) (.val none),
   low (.allow 3 (r1 8)) (.bit false), wake 4 (.begin 1 8), sees 4 none, corrupt 9, wake 9 (.begin 1 8), sees 9 (some fun _ => .idle),
   low (.allow 9 (r1 8)) (.bit false), low (.look (r1 8)) (.val (some 10)), wake 3 (.next 1 8), low (.allow 4 (r1 8)) (.bit true), corrupt 4,
   sees 4 (some (put (fun _ => .idle) (1, none) (.wait [1, 2] 8 [] (r1 8)))), wake 4 (.next 1 8), low .log (.log [(4, r1 8), (3, r1 8)])]
/-- Party 3 runs a session to its end. -/
noncomputable abbrev whole : Lines :=
  [approve 3 8, approve 3 6, corrupt 4, corrupt 9, wake 3 (.begin 1 8), low (.allow 3 (r1 8)) (.bit true), wake 3 (.next 1 6),
   low (.allow 3 (r2 8)) (.bit true), low (.look (r2 8)) (.val (some 108)), low (.look (r1 8)) (.val (some 10)), wake 3 (.next 1 8),
   low (.allow 3 r3) (.bit true), wake 3 (.next 1 8), wake 3 (.next 1 8), wake 3 (.begin 1 6), low .log (.log [(3, r3), (3, r2 8), (3, r1 8)]),
   corrupt 3, sees 3 (some (put (fun _ => .idle) (1, none) .done))]

/-- A refused call of begin makes no request and leaves the party idle. -/
theorem noEcho_refuses : Says (real 3) refused := by runs
/-- The first request is the first sum, a one-time slot serves one input, and a corrupted party runs no more code. -/
theorem noEcho_first : Says (real 2) first := by runs
/-- Each step waits for its delivery and uses the values delivered before. -/
theorem noEcho_whole : Says (real 3) whole := by runs
/-- Corruptions, calls of the source and of H, and requests for the key pass through the protocol and the simulator. -/
theorem noEcho_passes : Says (real 2) passes ∧ Says (simulated 2) passes := by constructor <;> runs
/-- The simulator gives the answers of the refused calls. -/
theorem simulated_refuses : Says (simulated 3) refused := by runs
/-- The simulator gives the answers of the first sum. -/
theorem simulated_first : Says (simulated 2) first := by runs
/-- The simulator gives the answers of the whole session. -/
theorem simulated_whole : Says (simulated 3) whole := by runs

/-- The simulator's copy of F_open logs a request of an honest member of an allowed set that holds the records, and refuses the others. -/
theorem copy_refuses (G : BB Nat Nat ⊕ Nat → List Nat → Rat) :
    let opens (i : Nat) (V R : List Nat) := ((W.impl (prg true) par {} (.inl (.opn i ⟨(1, 8, 1), V, R, fun _ => 0⟩))).run
      (ideal (prg true) pol 77 [7] still).adv ({}, (), [])).E fun x => G x.1.1 (x.1.2.log.map (·.1))
    opens 3 [3, 4, 9] [0, 1] = G (.inl (.bit true)) [3] ∧ ∀ x ∈ [opens 9 [3, 4, 9] [0], opens 5 [3, 4, 9] [0], opens 3 [3, 4] [0],
      opens 3 [3, 4, 9] [0, 1, 2], opens 3 [3, 4, 9] [0, 3]], x = G (.inl (.bit false)) [] := by
  unfolds [W.impl, hold, holdAll, ideal, exec, oracle, Test.still, Test.par, prg, read1, Cache.keep]

end Frm.Test.AdNoEcho
