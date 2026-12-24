import Proof.Dsa.Meaning
/-! # The data layouts of the targets -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa

/-- Word k is `scale` times entry π k of the NTT of f, modulo q, and at most `bound` in absolute value. -/
def Transform (π : Nat → Nat) (scale : Int) (bound : Nat) (b : Bytes) (f : Poly) : Prop :=
  ∀ k < 256, ((large b).at k).natAbs ≤ bound ∧ (large b).at k % q = scale * (ntt f).at (π k) % q

structure Shape where
  a64 : Bool
  /-- The entry of an NTT, and of a low part, in word k. -/
  (π σ : Nat → Nat)
  (hatScale t1Scale cScale : Int)
  (hatBound t1Bound cBound : Nat)
  /-- The offsets that a low part is added to or subtracted from, before and after c·s₂ is subtracted. -/
  (low low' : Params → Int)
  lowFlip : Bool
  /-- Windows and tails (c/machine_dsa.h) store s, −s, s instead of −s, s, −s. -/
  (windowFlip tailFlip : Bool)

def sign (flip : Bool) : Int := if flip then -1 else 1

def Shape.target (S : Shape) : Target where
  a64 := S.a64
  Hat := Transform S.π S.hatScale S.hatBound
  T1 := Transform S.π S.t1Scale S.t1Bound
  C := Transform id S.cScale S.cBound
  Low P b l := ∀ k < 256, (large b).at k = S.low P + sign S.lowFlip * l.at (S.σ k)
  Low' P b l := ∀ k < 256, (large b).at k = S.low' P + sign S.lowFlip * l.at (S.σ k)
  window η s t := .ofInt 8 (sign S.windowFlip * spread s t + η + 16 * (sign S.windowFlip * spread s (t + 128) + η))
  windowSize := 640
  termSize := 128
  tail s t := (integerToBytes (sign S.tailFlip * spread s (t / 2) % 65536).toNat 2).getD (t % 2) 0

/-- x86-64 with n words a register (gen/dsa_ring_x86.py). -/
def x86 (n : Nat) : Shape where
  a64 := false
  π k := k / (2 * n) * (2 * n) + k / n % 2 + 2 * (k % n / 2) + n * (k % 2)
  σ k := if n = 8 then k / 8 * 8 + [0, 1, 4, 5, 2, 3, 6, 7].getD (k % 8) 0 else k
  hatScale := 1
  t1Scale := 1
  cScale := -8192
  hatBound := 41 * q / 5
  t1Bound := 41 * q / 5
  cBound := 41 * q / 5
  low P := P.γ2
  low' P := P.γ2 - P.β - 1
  lowFlip := true
  windowFlip := true
  tailFlip := true

/-- AArch64 (gen/dsa_a64.py). -/
def neon : Shape where
  a64 := true
  π k := k
  σ k := k
  hatScale := -1
  t1Scale := -8192
  cScale := -1
  hatBound := 28 * q / 5
  t1Bound := 28 * q / 5
  cBound := 28 * q / 5
  low P := P.γ2
  low' P := P.γ2 - P.β - 1
  lowFlip := false
  windowFlip := false
  tailFlip := false

end PQ.Dsa
