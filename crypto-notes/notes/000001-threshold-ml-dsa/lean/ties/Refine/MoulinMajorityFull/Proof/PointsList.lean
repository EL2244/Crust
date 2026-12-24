import Refine.MoulinMajorityFull.Proof.PointsMath
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset Polynomial
variable {K : Type} [Field K]

def numL (seats : List ℕ) : List K := seats.map (Nat.cast : ℕ → K)

def colL (rows : List K) (length g : ℕ) : List K :=
  (List.range (rows.length / length)).map fun i => rows.getD (length * i + g) 0

def mixL (rows : List K) (length : ℕ) (ws : List (List K)) (out : List K) (across down : ℕ) : List K :=
  (List.range length).foldl (fun o g => (List.range ws.length).foldl
    (fun o r => o.set (across * g + down * r) (weighL (ws.getD r []) (colL rows length g))) o) out

def groupsN (count f : ℕ) : ℕ := count / (f + 1) + if count % (f + 1) = 0 then 0 else 1

def symbolsL (vs ps : List K) (f : ℕ) : List K :=
  ps.flatMap fun p => (List.range (groupsN vs.length f)).map fun g =>
    weighL ((vs.drop ((f + 1) * g)).take (f + 1)) (powL p (f + 1))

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

def FitL.new (seats : List ℕ) (f : ℕ) (ws : List (List K)) : FitL K :=
  let ps : List K := numL seats
  ⟨seats.length, ws ++ (ps.drop (f + 1)).map fun p => lagrL (ps.take (f + 1)) p, ws.length⟩

def FitL.atZero (seats : List ℕ) (f : ℕ) : FitL K := FitL.new seats f [lagrL (numL (seats.take (f + 1))) 0]

def FitL.coefficients (seats : List ℕ) (f : ℕ) : FitL K := FitL.new seats f (coefL (numL (seats.take (f + 1))) f)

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

end Refine.MoulinMajorityFull
