import Frm.TestProg
import Frm.LateCor
import Frm.LateSum
/-! Tests of the copies of the resource for openings that the simulators for late signer sets play on the ideal execution. -/
namespace Frm.Test.Played
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Late

def asked (k : Nat) (W G : List Nat) : Rq := ⟨(1, 8, k), W, G, fun _ => 0⟩
/-- Process 1 of party 3 has a delivery of an allowed request, process 0 an allowed request only, and party 4 a delivery only. -/
def start : SB' Nat Nat Nat Nat Nat :=
  { dl := [(3, 1, r2 8), (4, 0, r2 8)], allowed := [(3, r2 8)], log := [(4, r2 8, 1), (3, r1 8, 2), (3, r2 8, 3)], vs := fun _ => [5, 6, 7] }
/-- Requests from a corrupt party, from outside the set, for a small set, for too many records or for a record that the party does not
hold are refused. A value comes only if it is allowed and delivered. -/
def calls (v : Nat) : List ((SH Nat Nat Nat ⊕ LH Nat Nat Nat Nat Nat Nat) × Option (SB Nat Nat ⊕ BB Nat Nat ⊕ Nat)) :=
  [adv (.inl (.info 1 1)) (.inl (.pub none)), adv (.inl (.info 3 1)) (.inl (.pub (some 2))), adv (.inr 2) (.inr 7),
   adv (.inl (.opn 9 (asked 0 [3, 4, 9] [1]))) (.inl (.bit false)), adv (.inl (.opn 5 (asked 0 [3, 4, 9] [1]))) (.inl (.bit false)),
   adv (.inl (.opn 3 (asked 0 [3, 4] [1]))) (.inl (.bit false)), adv (.inl (.opn 3 (asked 0 [3, 4, 9] [0, 1, 2]))) (.inl (.bit false)),
   adv (.inl (.opn 3 (asked 0 [3, 4, 9] [1, 3]))) (.inl (.bit false)), adv (.inl (.opn 3 (asked 0 [3, 4, 9] [3, 1]))) (.inl (.bit false)),
   adv (.inl (.opn 3 (asked 0 [3, 4, 9] [1, 2]))) (.inl (.bit true)), adv (.inl (.get 3 0 (r2 8))) (.inl (.val none)),
   adv (.inl (.get 4 0 (r2 8))) (.inl (.val none)), adv (.inl (.get 3 1 (r2 8))) (.inl (.val (some v)))]

/-- With verified openings the value is the one logged for the party and the request, and with sums the one opened at its step. -/
theorem played : Says ((⟨_, start, Late.impl (prg true) par⟩ : Simu _ _ _ _).on (ideal (prg true) pol 77 [7] still)) (calls 3) ∧
    Says ((⟨_, start, Late.Sum.impl (prg true) par⟩ : Simu _ _ _ _).on (ideal (prg true) pol 77 [7] still)) (calls 6) := by
  constructor <;> steps [calls, start, asked, Simu.on, Late.Sum.impl, Late.impl, Late.value, Late.hold, Late.holdAll, ideal, exec, oracle, still,
    par, prg, read1, lazy, look, E_one, Cache.keep, Prg.name, r1, r2]

/-- A refused request leaves no entry in the log of sums. -/
theorem sum_log (G) : (((Late.Sum.impl (Pb := Nat) (A := Unit) (C := Unit) (prg true) par {} (.inl (.opn 3 (r1 8)))).map (·.2.log)).run
      (fun s _ => .pure (.inl (.pub none), s)) ()).E G = G ([], ()) := by
  unfolds [Late.Sum.impl, Late.hold, Late.holdAll, par, r1]

/-- The value of a step is that of the echo, one that has opened, or the next one of the ideal execution, which is then kept. -/
theorem values : Says ((⟨_, fun _ => [], Late.value (prg false)⟩ : Simu _ _ _ _).on (ideal (prg false) pol 77 [7] still))
    [hon (.approve (3, 8, none)) .unit, adv (0, 8, 0) 55, stops (0, 8, 1)] ∧
    ∀ G, ((((Late.value (A := Unit) (C := Unit) (prg false) (fun _ => [4]) (1, 8, 2)).map fun x => (x.1, x.2 (1, some 8), x.2 (1, none))).run
      (fun s _ => .pure (.inl (.val (some 9)), s + 1)) 0).E G = G ((9, [4, 9], [4]), 2)) := by
  constructor
  · steps [Simu.on, Late.value, ideal, exec, pubs, ESt.Ready, oracle, still, prg, Prg.name]
  · unfolds [Late.value, prg, Prg.name]

/-- Openings that need all of the set are openings by quorums with the set as the only quorum. -/
theorem whole_sets :
    let r := req 0 [3, 4, 9] [1]
    Says ((toQ _ _ _ _ _ _).on ((qbox par whole).on still))
      [hon (.opn 3 r) (.bit true), adv (.inl (.allow 3 r)) (.inl (.bit false)), hon (.opn 4 r) (.bit true),
       adv (.inl (.allow 3 r)) (.inl (.bit true)), adv (.inl .log) (.inl (.log [(4, r, 7713), (3, r, 7713)])), adv (.inr ()) (.inr 0)] := by
  steps [Simu.on, toQ, qbox, Arrives, whole, box, still, par, req, readAll, read1, Cache.keep, Cache.val, BSt.Asked]

end Frm.Test.Played
