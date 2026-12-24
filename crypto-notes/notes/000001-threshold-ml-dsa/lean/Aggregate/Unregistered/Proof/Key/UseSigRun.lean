import Aggregate.Unregistered.Proof.Key.SigFullIx
import Aggregate.Unregistered.Statement.Key.Use

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Use

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Unregistered.SigFull

def pairB (j : ℕ) : Bool :=
  bif Nat.blt j 6989 then Nat.blt j 249 || Nat.ble 256 j
  else bif Nat.blt j 8160 then Nat.ble 7632 j && Nat.blt (Nat.mod (Nat.sub j 7632) 96) 32 else Nat.blt j 8184

def termsB : List Term → Bool
  | [] => true
  | t :: l => bif pairB (wordOf t) then termsB l else false

def rowB (x : AndW) : Bool := termsB x.1.terms && (termsB x.2.1.terms && termsB x.2.2.1.terms)

def unitWB (u : Call) : Bool := (List.finRange 25).all fun l => termsB (u.input l).terms

theorem in_pre : (row0 [] ++ glueAnds ++ selAnds ++ step1 sLF).all rowB = true := by decide +kernel
theorem in_th : (step2 sLF).all rowB = true := by decide +kernel
theorem in_bf : (step3 sLF).all rowB = true := by decide +kernel
theorem in_floyd : floydRows.all rowB = true := by decide +kernel
theorem in_dec : decodeList.all rowB = true := by decide +kernel
theorem in_count : countList.all rowB = true := by decide +kernel
theorem in_units : (pair0 ++ [u1 []] ++ pair2 ++ u3).all unitWB = true := by decide +kernel

end Aggregate.Circuit.Unregistered.Use
