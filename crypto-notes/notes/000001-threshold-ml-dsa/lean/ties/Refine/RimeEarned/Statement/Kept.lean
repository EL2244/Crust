import Refine.RimeEarned.Statement.Calls
/-! # A kept rest is tested before it is handed out

Beside each set under which it keeps a rest and a share, a process keeps a check value of 64 bits. The claims hold on any values
in memory, with no relation to a load. The value is no hash: it is meant for faults, and changes of several values, or of the set with the first byte of the name, can cancel.
It reads neither the party nor the lengths of the two lists.
A change before the values were kept, and the copy that a state holds, are not tested.
That Open hands the fault on, and that the sample host then ends, is not stated. -/
noncomputable section
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped
/-- One more word in a check value. -/
def stir (c w : BitVec 64) : BitVec 64 :=
  let x := (c ^^^ w) * 0x9e3779b97f4a7c15#64
  x ^^^ (x >>> 32)
/-- The check value of a set with a list of words. -/
def checkOf (set : BitVec 64) (ws : List (BitVec 64)) : BitVec 64 := ws.foldl stir (~~~set)
/-- The bytes of a name, and then all values of the rest and of the share, in their order, each modulo 2^64. -/
def wordsOf (gid : Array U8 64#usize) (x : signer.Formed) : List (BitVec 64) :=
  (gid.val.map fun v => BitVec.ofNat 64 v.val) ++ (x.rest.val.flatMap fun a => a.val.map fun v => BitVec.ofInt 64 v.val) ++
    x.answer.val.flatMap fun a => a.val.map fun v => BitVec.ofInt 64 v.val
/-- Take a set for which the crate's search gives place t of the list of the key at place a. Where the call returns, it leaves the process as it was,
and gives the rest and share at place t if they give the kept check value beside the asked set and name, and else a fault. -/
def KeptTested : Prop := ∀ [rime_earned.Ext] (y : process.Process) gid (set : U64) (a t : Usize) (k : process.Held) r y',
  y.key gid = ok a → y.keys.val[a.val]? = some k → process.place_of k.sets.deref set = ok t → t.val < k.sets.length →
  y.formed gid set = ok (r, y') → y' = y ∧ ∃ z c, k.rests.val[t.val]? = some z ∧ k.checks.val[t.val]? = some c ∧
    r = if checkOf set.bv (wordsOf gid z) = c.bv then .Ok z else .Err .Fault
/-- The check value changes with the set alone and with one word alone, and further words of zero give zero only where
the words before them do. -/
def CheckSees : Prop := (∀ s s' ws, s ≠ s' → checkOf s ws ≠ checkOf s' ws) ∧
  (∀ s us vs w w', w ≠ w' → checkOf s (us ++ w :: vs) ≠ checkOf s (us ++ w' :: vs)) ∧
  ∀ s us n, checkOf s us ≠ 0 → checkOf s (us ++ List.replicate n 0) ≠ 0
def RestsKept : Prop := KeptTested ∧ CheckSees
end Refine.RimeEarned
