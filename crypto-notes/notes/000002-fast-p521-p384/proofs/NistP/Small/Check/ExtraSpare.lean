import NistP.Small.Check.ExtraGroup
import NistP.Small.Check.SeamLanes
/-! # The spare claims as fastp_extend leaves them (part of the statements) -/
namespace NistP.Small.Extra
open Expect.Batch

/-- The words from spareAt on, if they lie in one run of those that fastp_extend writes -/
def spareWords (D : Dump) : List Nat := ((D.more.find? fun x => x.1 ≤ spareAt && spareAt + 400 ≤ x.1 + x.2.length).map fun x => (x.2.drop (spareAt - x.1)).take 400).getD []
def spareByte (l : List Nat) (i : Nat) : UInt8 := .ofNat (l.getD (i / 8) 0 / 256 ^ (i % 8))
/-- Number k % 6 of spare claim k / 6 -/
def spareBytes (D : Dump) (k : Nat) : List UInt8 := (List.range' (400 * (k / 6) + D.form.size * (k % 6)) D.form.size).map (spareByte (spareWords D))

/-- As groupGiven, with G's public tables in place of their start -/
def claimsGiven (D : Dump) (c : Case) : List Given := (groupGiven D c).filter (fun g => g.input != 30 && g.input != 31) ++ Seam.publicGiven D (fun _ => 72) 1

end NistP.Small.Extra
