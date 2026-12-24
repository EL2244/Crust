import Gyre.Async.Proof.Signing.Run
open Common
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]

variable (σ : State ℕ (V L))
def dealtOf (s : Sid ℕ (V L)) (b i : ℕ) : Option (List (List (V L)) × Header ℕ (V L)) :=
  if h : ∃ z : List (List (V L)) × Header ℕ (V L), DealtBy σ s i z.1 z.2 ∧ z.2.b = b then some h.choose else none

def pubM (s : Sid ℕ (V L)) (k : ℕ) : Option (Pub ℕ (V L)) :=
  if h : ∃ pub, σ.Had (.used s (.pre k) 2 pub) then some h.choose else none
def dealsM (s : Sid ℕ (V L)) : Option (List (Stmts ℕ (V L))) :=
  if h : ∃ Ds, ∃ k pub, σ.Had (.used s (.pre k) 2 pub) ∧ pub.deals = Ds then some h.choose else none

end Gyre.Async.Fallback
