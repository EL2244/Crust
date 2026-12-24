import Proof.Twin.Fips204
/-! # What the samplers accept from a given number of bytes -/
namespace PQ.Math.Dsa
open PQ.Spec PQ.Spec.Dsa

def part {α : Type} (l : List α) (o n : Nat) : List α := (l.drop o).take n

def Below (n : Nat) (f : Poly) : Prop := ∀ k < 256, (f.at k).natAbs < n

/-- The coefficients that Algorithm 30 accepts. -/
def triples : List Byte → List Int
  | b0 :: b1 :: b2 :: r => (coeffFromThreeBytes b0.toNat b1.toNat b2.toNat).toList ++ triples r
  | _ => []

/-- The coefficients that Algorithm 31 accepts. -/
def halves (η : Nat) (z : List Byte) : List Int :=
  z.flatMap fun b => (coeffFromHalfByte η (b.toNat % 16)).toList ++ (coeffFromHalfByte η (b.toNat / 16)).toList

/-- One byte of the shuffle of Algorithm 29: the state is i and the positions of the nonzero coefficients so far. -/
def ballStep (s : Nat × List Nat) (b : Byte) : Nat × List Nat :=
  if s.1 < 256 ∧ b.toNat ≤ s.1 then (s.1 + 1, s.2.map (fun t => if t = b.toNat then s.1 else t) ++ [b.toNat]) else s

def ballWalk (τ : Nat) (z : List Byte) : Nat × List Nat := (z.drop 8).foldl ballStep (256 - τ, [])

end PQ.Math.Dsa

namespace PQ.Dsa
open Spec Spec.Dsa

def sBytes (η : Nat) : Nat := 32 * bitlen (2 * η)
def zBytes (γ1 : Nat) : Nat := 32 * (1 + bitlen (γ1 - 1))

/-- For each half-byte: 1 if it is accepted. -/
def verdicts (η : Nat) (z : List Byte) : List Byte :=
  z.flatMap fun b => [b.toNat % 16, b.toNat / 16].map fun x => if (coeffFromHalfByte η x).isSome then 1 else 0

end PQ.Dsa
