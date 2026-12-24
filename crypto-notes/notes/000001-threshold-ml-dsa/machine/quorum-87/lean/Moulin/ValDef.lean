import MoulinProg.CDef
/-! The circuits of Program as values on the shares of one party: signs, bits, comparisons, slots. -/
namespace Threshold.Moulin.Val
open E2E hiding Vec Head
open Lean.Grind Fields MM MM.Pg Threshold.JPf
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

/-- A comparison as values: lt and eq of its segments. -/
abbrev SV := (Nat → FP) × (Nat → FP)
def digV (g : Nat → FP) (β π : Nat → FP) (i : Nat) : FP :=
  g 0 + (g 1 - g 0) * β (2 * i) + (g 2 - g 0) * β (2 * i + 1) + (g 0 - g 1 - g 2 + g 3) * π i
def segV (β π : Nat → FP) (bd n : Nat) : SV :=
  (fun k => digV (fun x => ind (x < bd / 4 ^ (n - 1 - k) % 4)) β π (n - 1 - k),
   fun k => digV (fun x => ind (x = bd / 4 ^ (n - 1 - k) % 4)) β π (n - 1 - k))
/-- Product u < n - 1 of a step on n segments, and the segments after the step on the results w. -/
def stepP (s : SV) (u : Nat) : FP × FP := (s.2 (2 * (u / 2)), if u % 2 = 0 then s.1 (2 * (u / 2) + 1) else s.2 (2 * (u / 2) + 1))
def stepV (n : Nat) (s : SV) (w : Nat → FP) : SV :=
  (fun j => if j < n / 2 then s.1 (2 * j) + w (2 * j) else s.1 (n - 1),
   fun j => if j < n / 2 then (if 2 * j + 2 = n then 0 else w (2 * j + 1)) else s.2 (n - 1))
def numV (β : Nat → FP) (n : Nat) : FP := lsum (List.range n) fun j => 2 ^ j * β j
def slotV (k : Nat) (a : Nat → FP) : FP := lsum (List.range 256) fun i => omL ^ (k * i) * a i
/-- The coefficients of the product with the values v at the slots 0 to 324. -/
def lauV (v : Nat → FP) (m : Nat) : FP := 648⁻¹ * lsum (List.range 648) fun k => omL ^ (k * (648 - m)) * v (min k (648 - k))
def foldV (v : Nat → FP) (m : Nat) : FP := lauV v m - lauV v (m + 392)

/- s are the shares as dealt, z the opened values. -/
variable (s : Val → FP) (z : Nat → FP)
def sgV (n : Nat) : FP := (LK.lowRoot (z n))⁻¹ * s (.inl n)
def bitV (n : Nat) : FP := 2⁻¹ * (1 + sgV s z n)

/-- The results of the relation t under the working mask c and under the output mask c. -/
def wireK (c t : Nat) : FP := s (.inl (22628 + c)) + z t
def outK (c t : Nat) : FP := s (.inr (98 + c)) + z t
def candK (c t : Nat) : FP := bitV s z (19500 + 34 * c + t)
def piK (c d : Nat) : FP := wireK s z (17 * c + d) (29128 + 17 * c + d)
def pairK (n : Nat) : Nat := pairNo (fun j => z (22628 + j)) n
def tritV (j : Nat) : FP := bitV s z (3 * j) + 2 * bitV s z (3 * j + 1) + 4 * bitV s z (3 * j + 2) + -2
def sK (i : Nat) : FP := tritV s z (pairK z i)
/-- The factors of product n of round 4. -/
def fac4 (n : Nat) : FP × FP := if n < 6500 then (bitV s z (3 * n + 2), bitV s z (3 * n) + bitV s z (3 * n + 1))
  else (bitV s z (19500 + (2 * (n - 6500) + 1)), bitV s z (19500 + 2 * (n - 6500)))
/-- Slot k of polynomial b of s. -/
def slotK (b k : Nat) : FP := slotV k fun n => sK s z (256 * b + n)
/-- Γ and Γ', and the factors of the squares of round 6. -/
def gamV (m : Nat) : FP := foldV (fun k => outK s z (3840 + k) (34532 + k)) m
def gamW (m : Nat) : FP := foldV (fun k => wireK s z (1564 + k) (34857 + k)) m
def sqK (n : Nat) : FP :=
  if n < 128 then (if n % 2 = 0 then gamV s z (n / 2 + 1) else if n / 2 < 63 then gamV s z (127 - n / 2) else 0) else gamW s z (n - 127)
def xK (j : Nat) : FP := wireK s z (3361 + j) (36654 + j)
def testV (n : Nat) : FP :=
  if n = 0 then gamV s z 0 else if n < 65 then xK s z (n - 1)
  else if n < 70 then lsum (List.range (if n < 69 then 15 else 4)) fun j => xK s z (15 * (n - 65) + j)
  else if n = 70 then lsum (List.range 64) (xK s z) else if n = 71 then gamW s z 0 else xK s z 64
/-- First mask, relation and product of step t of the first and of the second group of comparisons. -/
def mk1 (t : Nat) : Nat := [1889, 3426, 4162, 4530, 4714].getD t 0
def rl1 (t : Nat) : Nat := [35182, 36719, 37455, 37823, 38007].getD t 0
def pr1 (t : Nat) : Nat := [15214, 16941, 17677, 18045, 18229].getD t 0
def mk2 (t : Nat) : Nat := [4806, 7142, 8310, 8894].getD t 0
def rl2 (t : Nat) : Nat := [38264, 40600, 41768, 42352].getD t 0
def pr2 (t : Nat) : Nat := [18321, 20657, 21825, 22409].getD t 0
def less1 (c : Nat) : Nat → SV
  | 0 => segV (candK s z c) (piK s z c) primeP 17
  | t + 1 => stepV (segs 17 t) (less1 c t) fun u => wireK s z (mk1 t + c * (segs 17 t - 1) + u) (rl1 t + c * (segs 17 t - 1) + u)
def pickK (n : Nat) : Nat := pick (fun c => z (38099 + c)) n
def bound2 (i : Nat) : Nat :=
  if i % 2 = 0 then (z (38191 + i / 2)).val + 1 else ((((z (38191 + i / 2)).val : Int) - Pg.cap (i / 2)) % primeP).toNat
def less2 (i : Nat) : Nat → SV
  | 0 => segV (candK s z (pickK z (i / 2))) (piK s z (pickK z (i / 2))) (bound2 z i) 17
  | t + 1 => stepV (segs 17 t) (less2 i t) fun u => wireK s z (mk2 t + i * (segs 17 t - 1) + u) (rl2 t + i * (segs 17 t - 1) + u)
/-- The public part of relation h of round 16, and the part from the comparisons S. -/
def indK (h : Nat) : FP :=
  lsum (List.range (37 - h)) (fun j => ind ((z (38191 + (37 * h + j))).val < Pg.cap (37 * h + j))) - nat (36 - h)
def ltK (S : Nat → SV) (h : Nat) : FP := lsum (List.range (37 - h)) fun j => (S (2 * (37 * h + j))).1 0 - (S (2 * (37 * h + j) + 1)).1 0

/-- Product n after the squares, the linear part less the mask of relation t, and the value of relation t. -/
def prodNo (R : Par) (cs : List Common) (n : Nat) : FP × FP := (prodsOf (R.log cs) s).getD (nsq R + n) (0, 0)
def linAt (R : Par) (cs : List Common) (t : Nat) : FP := ((R.log cs).rel t).lin.eval s
def relAt (R : Par) (cs : List Common) (t : Nat) : FP := ((R.log cs).rel t).eval s
/-- The first relation of the round with number r + 2. -/
def rel0 (R : Par) (r : Nat) : Nat := (R.lens.take (r - 1)).sum
end
end Threshold.Moulin.Val
