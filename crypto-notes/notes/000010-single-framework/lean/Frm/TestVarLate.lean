import Frm.TestProg
import Frm.LateCor
/-! Tests of openings by quorums, processes, and parties with late signer sets and copies, on small systems. -/
namespace Frm.Test.Late
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Late

/-- A quorum has two or more members. -/
def pair (_ V : List Nat) : Prop := 2 ≤ V.length
/-- A session names a set among the holders, and party 4 can be reset. -/
def place (named : Bool) : Par Nat := ⟨fun H W => W ⊆ H, pair, (· == 4), named⟩

/-- A value is allowed for a party that asked, through a quorum of the set that has the party and whose honest members asked. -/
theorem qbox_allows :
    let r := req 0 [3, 4, 5, 9] [1]
    Says ((qbox par pair).on still)
      [hon (.opn 3 r) (.bit true), adv (.inl (.allow 3 r [3, 4])) (.inl (.bit false)), adv (.inl (.allow 9 r [3, 9])) (.inl (.bit false)),
       adv (.inl (.allow 3 r [3])) (.inl (.bit false)), hon (.opn 4 r) (.bit true), adv (.inl (.allow 3 r [4, 9])) (.inl (.bit false)),
       hon (.opn 8 (req 0 [3, 4, 8] [1])) (.bit true), adv (.inl (.allow 3 (req 0 [4, 5, 3] [1]) [3, 9])) (.inl (.bit false)),
       hon (.opn 3 (req 1 [3, 4, 5] [1])) (.bit true), adv (.inl (.allow 3 (req 1 [3, 4, 5] [1]) [3, 9])) (.inl (.bit false)),
       hon (.get 3 r) (.val none), adv (.inl (.allow 3 r [3, 9])) (.inl (.bit true)), hon (.get 3 r) (.val (some 7713)),
       hon (.get 4 r) (.val none), adv (.inl (.allow 4 r [3, 4])) (.inl (.bit true)), hon (.get 4 r) (.val (some 7713)),
       hon (.get 3 r) (.val (some 7713)),
       adv (.inl .log) (.inl (.log [(3, req 1 [3, 4, 5] [1], 7713), (8, req 0 [3, 4, 8] [1], 7713), (4, r, 7713), (3, r, 7713)]))] := by
  steps [qbox, Arrives, pair, box, still, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

/-- A process gets an allowed value only while the adversary's last list names the process and the request. -/
theorem proc_delivers :
    let r := req 0 [3, 9, 9] [1]
    Says (proc.on ((box par).on still))
      [hon (.info 3 1) (.pub (some 2)), hon (.info 1 1) (.pub none), hon (.opn 9 r) (.bit false), hon (.opn 3 r) (.bit true),
       adv (.inl [(3, 1, r)]) (.inl ()), hon (.get 3 1 r) (.val none), adv (.inr (.inl (.allow 3 r))) (.inr (.inl (.bit true))),
       hon (.get 3 0 r) (.val none), hon (.get 3 1 r) (.val (some 7713)), hon (.info 3 1) (.pub (some 2)), hon (.opn 3 r) (.bit true),
       hon (.get 3 1 r) (.val (some 7713)), adv (.inl [(3, 2, r)]) (.inl ()), hon (.get 3 1 r) (.val none),
       hon (.get 3 2 r) (.val (some 7713))] := by
  steps [proc, box, still, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

/-- An approval counts for its party and input. One that names a set counts for that set, and only if names count. -/
theorem approvals :
    (place false).Approved [(3, 8, none)] 3 [3, 4] 8 ∧ ¬ (place true).Approved [(3, 8, none)] 4 [3, 4] 8 ∧
      ¬ (place true).Approved [(3, 8, none)] 3 [3, 4] 6 ∧ (place true).Approved [(3, 8, some [3, 4])] 3 [3, 4] 8 ∧
      ¬ (place false).Approved [(3, 8, some [3, 4])] 3 [3, 4] 8 ∧ ¬ (place true).Approved [(3, 8, some [3, 4])] 3 [3, 5] 8 := by
  simp [Par.Approved, place]

/-- Process 0 of an honest party runs, other processes only if the party can be reset, and no process of a corrupt party. -/
theorem processes : Runs (· == 9) (· != 3) 3 0 ∧ ¬ Runs (· == 9) (· != 3) 3 1 ∧ Runs (· == 9) (· != 3) 4 0 ∧ Runs (· == 9) (· != 3) 4 1 ∧
    ¬ Runs (· == 9) (· != 3) 9 0 ∧ ¬ Runs (· == 9) (· != 3) 9 1 := by
  simp [Runs]

abbrev Line (N D : Type) := (SH Nat Nat Nat ⊕ Ev Nat Nat Nat ⊕ (Dl Nat (Lab Nat Nat) Nat Nat ⊕ N) ⊕ Nat) × Option (SB Nat Nat ⊕ Unit ⊕ (Unit ⊕ D) ⊕ Nat)
variable {N D : Type}
abbrev start (i n a : Nat) (W : List Nat) (m : Nat) : Line N D := adv (.inl (.act i n (.begin a W m))) (.inl ())
abbrev step (i n m : Nat) : Line N D := adv (.inl (.act i n (.next 1 m))) (.inl ())
abbrev copy (i n n' : Nat) : Line N D := adv (.inl (.copy i n n')) (.inl ())
abbrev hands (l : Dl Nat (Lab Nat Nat) Nat Nat) : Line N D := adv (.inr (.inl (.inl l))) (.inr (.inl (.inl ())))
abbrev asks (a : N) (c : D) : Line N D := adv (.inr (.inl (.inr a))) (.inr (.inl (.inr c)))

/-- A process begins only if it runs, the slot has holders among which the named set lies, the set is allowed and has the party,
and the party approved the input. -/
def refusals : List (Line Unit (List Nat)) :=
  [hon (.key 3) (.key (some 1)), hon (.hash 2) (.y 7), hon (.approve (4, 8, none)) .unit, start 3 0 1 [3, 4, 9] 8,
   hon (.approve (3, 8, some [3, 4, 9])) .unit, hon (.approve (3, 6, none)) .unit, hon (.approve (9, 8, none)) .unit,
   hon (.approve (6, 8, none)) .unit, start 9 0 1 [3, 4, 9] 8, start 6 0 1 [3, 4, 9] 8, start 3 0 1 [3, 4, 9] 7, start 3 1 1 [3, 4, 9] 8,
   start 4 0 5 [3, 4, 9] 8, start 4 0 2 [3, 4, 9] 8, start 4 0 1 [3, 4] 8, step 4 0 8, asks () [],
   start 3 0 1 [3, 4, 9] 8, start 4 1 1 [3, 4, 9] 8, start 4 1 1 [3, 4, 9] 8, start 4 0 1 [3, 4, 9] 8, asks () [4, 4, 3]]
/-- The parties answer the calls of `refusals` as listed. -/
theorem late_refuses : Says (Late.scheme (prg true) pol (place true) [7] spy) refusals := by
  steps [refusals, Late.scheme, Late.run, Late.party, Late.infos, request, echo, proc, Runs, Par.Approved, oracle, pol, place, prg, lazy, look,
    E_one, Prg.name, spy]

abbrev QLine := Line (QN Nat (Lab Nat Nat) Nat Nat ⊕ Unit) (BD Nat (Lab Nat Nat) Nat Nat ⊕ Nat)
abbrev logs (l : List (Nat × Rq × Nat)) : QLine := asks (.inl .log) (.inl (.log l))
abbrev lets (i : Nat) (r : Rq) (V : List Nat) (b : Bool) : QLine := asks (.inl (.allow i r V)) (.inl (.bit b))

/-- A one-time slot: the echo comes first, a step waits for the delivery to its process, and a process begins one input. -/
def once : List QLine :=
  [hon (.approve (3, 8, none)) .unit, hon (.approve (3, 6, none)) .unit, start 1 0 1 [3, 4, 9] 8, start 3 1 1 [3, 4, 9] 8,
   start 3 0 1 [3, 4, 9] 8, start 3 0 1 [3, 4, 9] 6, logs [(3, r0 8, 55)], lets 3 (r0 8) [3, 4] false, hands [(3, 0, r0 8)], step 3 0 8, logs [(3, r0 8, 55)],
   hands [], lets 3 (r0 8) [3, 9] true, step 3 0 8, logs [(3, r0 8, 55)], hands [(3, 0, r0 8)], step 3 0 6,
   lets 3 (r1 8) [3, 9] true, hands [(3, 0, r1 8), (3, 0, r2 8), (3, 0, r3)], step 3 0 6, lets 3 (r2 8) [3, 9] true, step 3 0 8,
   lets 3 r3 [3, 9] true, step 3 0 8, step 3 0 8, start 3 0 1 [3, 4, 9] 6,
   logs [(3, r3, 128), (3, r2 8, 108), (3, r1 8, 10), (3, r0 8, 55)], asks (.inr ()) (.inr 0), adv (.inr (.inr 8)) (.inr (.inr 7))]
/-- The parties answer the calls of `once` as listed. -/
theorem late_once : Says (Late.scheme (prg true) pol (place false) [7] ((qbox par pair).on still)) once := by
  steps [once, Late.scheme, Late.run, Late.party, Late.infos, Late.advance, request, echo, proc, Runs, Par.Approved, qbox, Arrives, pair, box,
    readAll, oracle, still, pol, par, place, prg, read1, lazy, look, E_one, Cache.keep, Cache.val, Prg.name, HP.prog, BSt.Asked, r0, r1, r2, r3]

/-- A reusable slot has no echo. A copy of a process goes on from the copied state, and a party that cannot be reset is not copied. -/
def many : List QLine :=
  [hon (.approve (4, 8, none)) .unit, hon (.approve (3, 8, none)) .unit, start 4 0 1 [3, 4, 9] 8, copy 4 0 1, copy 4 2 0,
   start 4 1 1 [3, 4, 9] 8, logs [(4, r1 8, 10)], start 4 0 1 [3, 4, 9] 8, start 3 0 1 [3, 4, 9] 8, copy 3 1 0, start 3 0 1 [3, 4, 9] 8,
   logs [(3, r1 8, 10), (4, r1 8, 10), (4, r1 8, 10)], lets 4 (r1 8) [4, 9] true, hands [(4, 1, r1 8)], step 4 0 8, step 4 1 8, step 4 1 8,
   logs [(4, r2 8, 108), (3, r1 8, 10), (4, r1 8, 10), (4, r1 8, 10)]]
/-- The parties answer the calls of `many` as listed. -/
theorem late_many : Says (Late.scheme (prg false) pol (place false) [7] ((qbox par pair).on still)) many := by
  steps [many, Late.scheme, Late.run, Late.party, Late.infos, Late.advance, request, copied, proc, Runs, Par.Approved, qbox, Arrives, pair, box,
    readAll, oracle, still, pol, par, place, prg, read1, lazy, look, E_one, Cache.keep, Cache.val, Prg.name, HP.prog, BSt.Asked, r1, r2]

/-- The simulator on the ideal execution gives the answers of the parties on both runs. On the one-time slot the quorum is the allowed set of
the ideal execution. -/
theorem late_simulated : Says ((sim (prg true) pol (place false) par Unit Nat).on (ideal (prg true) ⟨(· == 9), (· = [3, 9])⟩ 77 [7] still)) once ∧
    Says ((sim (prg false) pol (place false) par Unit Nat).on (ideal (prg false) pol 77 [7] still)) many := by
  constructor <;> steps [once, many, Simu.on, Late.sim, Late.impl, Late.value, Late.hold, Late.holdAll, SB'.box, Late.party, Late.infos, Late.advance, request, echo, copied, Runs,
    Par.Approved, Arrives, pair, ideal, exec, pubs, ESt.Ready, Pol.Signed, Pol.Gate, Approved, oracle, still, pol, par, place, prg, read1, lazy,
    look, E_one, Cache.keep, Cache.val, Prg.name, HP.prog, BSt.Asked, r0, r1, r2, r3]

end Frm.Test.Late
