import Refine.MoulinHelped.Core.Statement.Readings.Shamir
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # The functions of shamir.rs on lists of field elements -/
noncomputable section
namespace Refine.Helped
open Rust hiding slice_eq array_eq
open moulin_core
open Finset Polynomial
variable {K : Type} [Field K]

def stepL (all : List K) (b : K) : List K :=
  (List.range (all.length + 1)).map fun c => (if c = 0 then 0 else all.getD (c - 1) 0) - b * all.getD c 0

def productL (ps : List K) : List K := ps.foldl stepL [1]

def quotV (all : List K) (a : K) : ℕ → ℕ → K
  | 0, _ => 0
  | n + 1, c => all.getD (c + 1) 0 + a * quotV all a n (c + 1)

variable [DecidableEq K]
def belowL (ps : List K) (a : K) : K := ((ps.filter (· ≠ a)).map (a - ·)).prod

def coefL (base : List K) (f : ℕ) : List (List K) :=
  (List.range (f + 1)).map fun c => base.map fun a => quotV (productL base) a (f + 1 - c) c * (belowL base a)⁻¹

structure FitL (K : Type) where
  parties : ℕ
  weights : List (List K)
  opens : ℕ

def FitL.new (parties : List ℕ) (f : ℕ) (ws : List (List K)) : FitL K :=
  let ps : List K := numL parties
  ⟨parties.length, ws ++ (ps.drop (f + 1)).map fun p => lagrL (ps.take (f + 1)) p, ws.length⟩

def FitL.atZero (parties : List ℕ) (f : ℕ) : FitL K := FitL.new parties f [lagrL (numL (parties.take (f + 1))) 0]

def FitL.coefficients (parties : List ℕ) (f : ℕ) : FitL K := FitL.new parties f (coefL (numL (parties.take (f + 1))) f)

def FitL.read (F : FitL K) (rows : List K) : List K × Option ℕ :=
  let length := rows.length / F.parties
  let all := F.weights.length
  let base := F.parties + F.opens - all
  let mixed := mixL (rows.take (length * base)) length F.weights (List.replicate (length * all) 0) all 1
  ((List.range length).flatMap fun g => (List.range F.opens).map fun r => mixed.getD (all * g + r) 0,
   (List.range length).find? fun g => (List.range all).any fun r =>
     decide (F.opens ≤ r ∧ mixed.getD (all * g + r) 0 ≠ rows.getD (length * (base + r - F.opens) + g) 0))

def FitL.open (F : FitL K) (rows : List K) : Option (List K) :=
  if (F.read rows).2 = none then some (F.read rows).1 else none

end Refine.Helped
