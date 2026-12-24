import Frm.TestProg
import Frm.LateSum
/-! Tests of late signer sets and copies of processes with no echo, on verified sums and openings. -/
namespace Frm.Test.LateSum
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Late Frm.Ad Frm.Ad.W

/-- A session names a set among the holders, and party 4 can be reset. -/
def place : Late.Par Nat := ⟨fun H W => W ⊆ H, fun W V => V = W, (· == 4), true⟩
abbrev Line (N D : Type) := (SH Nat Nat Nat ⊕ Ev Nat Nat Nat ⊕ (Dl Nat (Lab Nat Nat) Nat Nat ⊕ N) ⊕ Nat) × Option (SB Nat Nat ⊕ Unit ⊕ (Unit ⊕ D) ⊕ Nat)
variable {N D : Type}
abbrev start (i n a : Nat) (W : List Nat) (m : Nat) : Line N D := adv (.inl (.act i n (.begin a W m))) (.inl ())
abbrev step (i n m : Nat) : Line N D := adv (.inl (.act i n (.next 1 m))) (.inl ())
abbrev copy (i n n' : Nat) : Line N D := adv (.inl (.copy i n n')) (.inl ())
abbrev hands (l : Dl Nat (Lab Nat Nat) Nat Nat) : Line N D := adv (.inr (.inl (.inl l))) (.inr (.inl (.inl ())))
abbrev asks (a : N) (c : D) : Line N D := adv (.inr (.inl (.inr a))) (.inr (.inl (.inr c)))

/-- A process begins only if it runs, the slot has holders among which the named set lies, the set is allowed and has the party,
and the party approved the input. -/
theorem refuses : Says (Late.Sum.scheme (prg true) pol place [7] spy)
    [hon (.approve (4, 8, none)) .unit, start 3 0 1 [3, 4, 9] 8, hon (.approve (3, 8, some [3, 4, 9])) .unit,
     hon (.approve (9, 8, none)) .unit, hon (.approve (6, 8, none)) .unit, start 9 0 1 [3, 4, 9] 8, start 6 0 1 [3, 4, 9] 8,
     start 3 1 1 [3, 4, 9] 8, start 4 0 5 [3, 4, 9] 8, start 4 0 2 [3, 4, 9] 8, start 4 0 1 [3, 4] 8, step 4 0 8, asks () [],
     start 3 0 1 [3, 4, 9] 8, start 4 1 1 [3, 4, 9] 8, start 4 1 1 [3, 4, 9] 8, start 4 0 1 [3, 4, 9] 8, asks () [4, 4, 3]] := by
  steps [Late.Sum.scheme, Late.Sum.run, Late.run, Late.Sum.party, Late.infos, Late.advance, request, proc, Runs, Par.Approved, oracle, pol, place,
    prg, lazy, look, E_one, Prg.name, HP.prog, spy]

abbrev VLine := Line (VN Nat (Lab Nat Nat) Nat Nat ⊕ Unit) (VD Nat (Lab Nat Nat) Nat Nat ⊕ Nat)
abbrev logs (l : List (Nat × Rq)) : VLine := asks (.inl .log) (.inl (.log l))
abbrev lets (i : Nat) (r : Rq) (b : Bool) : VLine := asks (.inl (.allow i r)) (.inl (.bit b))
abbrev sees (r : Rq) (o : Option Nat) : VLine := asks (.inl (.look r)) (.inl (.val o))
/-- The first step is a sum. -/
def first (l : Lab Nat Nat) : Bool := l.2.2 == 1

/-- The first request is made with no echo, the slot is spent once, and a step waits for the delivery to its process. -/
def begun : List VLine :=
  [hon (.approve (3, 8, none)) .unit, hon (.approve (3, 6, none)) .unit, hon (.approve (4, 8, none)) .unit, start 1 0 1 [3, 4, 9] 8,
   start 3 1 1 [3, 4, 9] 8, start 4 0 1 [3, 4, 9] 6, start 3 0 1 [3, 4, 9] 8, start 3 0 1 [3, 4, 9] 6, logs [(3, r1 8)], sees (r1 8) none,
   lets 3 (r1 8) false, start 4 0 1 [3, 4, 9] 8, lets 9 (r1 8) false, hands [(3, 0, r1 8)], step 3 0 8, lets 3 (r1 8) true, hands [],
   step 3 0 8, logs [(4, r1 8), (3, r1 8)], sees (r1 8) (some 10), hands [(3, 0, r1 8)], step 3 0 6,
   logs [(3, r2 8), (4, r1 8), (3, r1 8)], sees (r2 8) (some 108), sees (r1 8) (some 10), asks (.inr ()) (.inr 0),
   adv (.inr (.inr 8)) (.inr (.inr 7))]
/-- A copy of a process goes on from the copied state, and values are kept in order. -/
def copiedRun : List VLine :=
  [hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit, start 3 0 1 [3, 4, 9] 8, start 4 0 1 [3, 4, 9] 8, copy 4 0 1,
   copy 3 1 0, lets 4 (r1 8) true, lets 3 (r1 8) true, hands [(3, 0, r1 8), (4, 1, r1 8), (4, 1, r2 8)], step 4 0 8, step 4 1 8, step 3 0 8,
   lets 4 (r2 8) true, step 4 1 8, logs [(4, r3), (3, r2 8), (4, r2 8), (4, r1 8), (3, r1 8)]]

macro "real" : tactic => `(tactic|
  steps [begun, copiedRun, first, Late.Sum.scheme, Late.Sum.run, Late.run, Late.Sum.party, Late.infos, Late.advance, request, copied, proc, Runs,
    Par.Approved, mbox, vbox, Shown, Ad.All, box, readAll, oracle, still, pol, Test.par, place, prg, read1, lazy, look, E_one, Cache.keep,
    Cache.val, Prg.name, HP.prog, BSt.Asked, r1, r2, r3])
macro "played" : tactic => `(tactic|
  steps [begun, copiedRun, first, Simu.on, Late.Sum.sim, Late.Sum.impl, Late.impl, Late.value, Late.hold, Late.holdAll, Late.Sum.party,
    Late.infos, Late.advance, request, copied, Runs, Par.Approved, Shown, Ad.All, ideal, exec, pubs, ESt.Ready, Pol.Signed, Pol.Gate, Approved,
    oracle, still, pol, Test.par, place, prg, read1, lazy, look, E_one, Cache.keep, Cache.val, Prg.name, HP.prog, r1, r2, r3,
    and_or_left, or_and_right, exists_or])

/-- The parties on verified sums and openings. -/
theorem begins : Says (Late.Sum.scheme (prg true) pol place [7] ((mbox first Test.par).on still)) begun := by real
/-- The parties answer the calls of `copiedRun` as listed. -/
theorem copies : Says (Late.Sum.scheme (prg true) pol place [7] ((mbox first Test.par).on still)) copiedRun := by real
/-- The simulator on the ideal execution gives the answers of the parties. -/
theorem begins_simulated :
    Says ((Late.Sum.sim first (prg true) pol place Test.par Unit Nat).on (ideal (prg true) pol 77 [7] still)) begun := by played
/-- The same with a copied session. -/
theorem copies_simulated :
    Says ((Late.Sum.sim first (prg true) pol place Test.par Unit Nat).on (ideal (prg true) pol 77 [7] still)) copiedRun := by played

end Frm.Test.LateSum
