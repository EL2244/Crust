import Caller.Stmt
import Caller.Binds
import Moulin.Stmt
/-! The game on forgery with the calling program in it: frames, files, orders and approvals. -/
namespace Threshold.Caller
open Skel Lang Moulin Classical
open E2E (Y)

/-- The reply of a test, and a file with its closing hash. -/
def says (tests : Test → Proc) (e : Test) (x : Args) : Bytes × Bytes :=
  (replies (marks keccakOracle (tests e) [x.pub, [], x.inp, x.msg, x.priv, x.coins])).headD ([], [])
def sealed (mark : Option Bytes) (b : Bytes) : Bytes := b ++ closing mark b
/-- A frame for the party who, whose slot holds the process slot. The adversary gives the sheet, the strings of the frame, the link key, the
coins and lengths of a new store, the operator's answer to a request, and other files in the place of secret and key file. -/
structure Frame where
  who : Id
  slot : Nat
  (sheet tag inp msg key coins : Octets)
  (pub sec : Nat)
  yes : Bool
  (secret share : Option Octets)
inductive Move (Q : Type) where
  | xof (p : Q) | make (p : Id) | claim (p : Id) (ek : Octets) | copy (h : Nat) (kg : Bool) | frame (f : Frame)
/-- An approval: the party, the values that the test gives to the operator, and the message. -/
abbrev Approval := Id × Bytes × Bytes
/-- What the calling program does on a frame: nothing, a start with message and private input, or a call with a message, after an approval or without. -/
inductive Order where
  | none
  | start (e : Entry) (other : Num) (msg priv : Bytes)
  | call (e : Entry) (msg : Octets) (yes : List Approval)
/-- The descriptions in a line are true and, for join, an honest party has written the name (D2). -/
def Named.Holds {σ : Type} (n : Named) (W : Num → Com) (w : World σ) : Prop :=
  (n.e ∈ [1, 4] → w.comDescr W (Fin.ofNat _ n.d) = some n.own.2) ∧ (n.e ∈ [3, 4] → w.comDescr W (Fin.ofNat _ n.other) = some n.their.2) ∧
  (n.e = 4 → ∃ y ∈ w.files, y.2.1.take 64 = n.task.take 64)
end Threshold.Caller
