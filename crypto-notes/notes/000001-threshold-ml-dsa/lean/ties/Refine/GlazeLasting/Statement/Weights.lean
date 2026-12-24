import Refine.GlazeLasting.Statement.Claim
import Refine.GlazeLasting.Statement.Arith
/-! # The digest, the lanes and the second weights of Check (section 6 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Rust Classical Finset
open Common (Bytes)
open Glaze (F cshake stream digest draws two)
open Glaze.Argument (sample)

/-- The count of terms, each slot and factor, and the value. -/
def Claim.code (c : Claim) : Bytes := two c.terms.length ++ c.terms.flatMap (fun t => two t.1 ++ le 6 t.2.val) ++ le 6 c.value.val
/-- The digest cx, if the counts fit two bytes and each slot lies below n. -/
def context (vw : Bytes) (group n : ℕ) (x : List Claim) : Option Bytes :=
  if x.length < 2 ^ 16 ∧ ∀ c ∈ x, c.terms.length < 2 ^ 16 ∧ ∀ t ∈ c.terms, t.1 < n then
    some (digest cshake "glaze-lasting/check" [vw, le 1 group, x.flatMap Claim.code]) else none
/-- For each of l lanes one weight modulo P for each claim, and then beta. -/
def lanes (cx : Bytes) (count l : ℕ) : Option (List (List F) × List ZQ) := do
  let f := cshake "glaze-lasting/lanes" cx
  let (psi, i) ← draws (draws (sample f) count) l 0
  let (beta, _) ← draws (drawQ f) l i
  pure (psi, beta)
/-- The weighted sum of the claims: its factor on each of n slots, and its value. -/
def weights (x : List Claim) (psi : List F) (n : ℕ) : List F :=
  (List.range n).map fun s => ∑ i ∈ range x.length, psi[i]! * ((x[i]!.terms.filter (·.1 = s)).map (·.2)).sum
def target (x : List Claim) (psi : List F) : F := ∑ i ∈ range x.length, psi[i]! * x[i]!.value
/-- The product with X modulo X^l - X - 4, on l coefficients, lowest first. -/
def timesX (v : List ZQ) : List ZQ :=
  (List.range v.length).map fun i => (if i = 0 then 4 * v[v.length - 1]! else v[i - 1]!) + if i = 1 then v[v.length - 1]! else 0
/-- Coefficient l of x + beta x', for a list that holds x and then x'. -/
def joined (beta both : List ZQ) (l : ℕ) : ZQ := both[l]! + ∑ m ∈ range beta.length, (timesX^[m] beta)[l]! * both[beta.length + m]!
open Polynomial in
/-- **These are the coefficients of x + beta x' modulo X^l - X - 4.** -/
def Product : Prop := let poly (v : List ZQ) : ZQ[X] := ∑ i ∈ range v.length, C v[i]! * X ^ i
  ∀ beta x x' : List ZQ, 2 ≤ beta.length → x.length = beta.length → x'.length = beta.length →
    X ^ beta.length - X - 4 ∣ poly ((List.range beta.length).map (joined beta (x ++ x'))) - (poly x + poly beta * poly x')
/-- xi and then xi', from omega and the 18 differences. -/
def second (cx : Bytes) (prover verifier l : ℕ) (sent : List ZQ) : Option (List ZQ) :=
  (draws (drawQ (stream cshake "glaze-lasting/second" [cx, le 1 prover ++ le 1 verifier, packZ sent])) (2 * l) 0).map (·.1)
/-- Bytes of a message on l lanes: l + 62 residues, a hash and a tag. -/
def size (l : ℕ) : ℕ := (132 * (l + 62) + 7) / 8 + 96

end Refine.GlazeLasting.Check
