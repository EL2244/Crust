import Gyre.Async.Statement.Game.Values
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]

variable (σ : State ℕ (V L))
def heldOf (s : Sid ℕ (V L)) : Option (Stmts ℕ (V L)) :=
  if h : ∃ D, σ.Had (.held (.deal s 1 D)) then some h.choose else none
def pub0 (D : Stmts ℕ (V L)) : Pub ℕ (V L) := ⟨[D], [], none, []⟩

def pubOf (s : Sid ℕ (V L)) (k : ℕ) : Option (Pub ℕ (V L)) :=
  if h : ∃ pub, σ.Had (.used s (.pre k) 1 pub) then some h.choose else none

def digOf (s : Sid ℕ (V L)) (k : ℕ) : Option (Digest ℕ (V L)) :=
  if h : ∃ dg, σ.Had (.digestHeld dg) ∧ dg.sid = s ∧ dg.st = .pre k then some h.choose else none
def proofOf (s : Sid ℕ (V L)) (k j : ℕ) : Option (Proof ℕ (V L)) :=
  if h : ∃ pf, σ.Had (.proved s (.pre k) 1 j pf) ∨ σ.Had (.proofHeld s (.pre k) 1 j pf) then some h.choose else none

def rawOf (u : Use) (d : V L) : V L := match u with
  | .point (.mask _) => Pi.single 0 (d 0)
  | _ => d
end Gyre.Async.Base
