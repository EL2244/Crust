import Witness.Claims.Seeds
import Proof.Math.DsaShown
import Proof.Math.DsaNtt
/-!
# Round functions under which keys with different K or s₁ give the same signature

The matrix is 0 and the first attempt is accepted. For the key with another s₁ the mask is changed by the challenge.
-/
namespace PQ.Tells
open Spec Spec.Keccak Spec.Dsa Math.Dsa PQ.Dsa

def fives : State := List.replicate 25 0x5555555555555555
def blank : State := List.replicate 24 0 ++ [1]
/-- Block n of 136 bytes of the number N. -/
def out (N n : Nat) : State := (List.range 17).map (fun i => .ofNat 64 (N >>> (64 * (17 * n + i)))) ++ [0, 0, 0, 0, 0, .ofNat 64 n, 0, 2]

/-- SHAKE128 of a short string gives zeros, SHAKE256 of 64 bytes and two zeros gives N, and of other strings bytes 0x55. -/
@[reducible] def giving (N : Nat) : Perm := rounds (fun a =>
  if a.getD 20 0 = 0x8000000000000000 ∨ a.getD 24 0 = 1 then blank else if a.getD 24 0 = 2 then out N ((a.getD 22 0).toNat + 1)
  else if a.getD 24 0 = 0 ∧ a.getD 8 0 = 0x1f0000 then out N 0 else fives) fun a => by
    repeat' split
    all_goals simp [blank, out, fives]

def bytes55 (n : Nat) : Bytes := List.replicate n 0x55
def os : List Nat := (challenge 39 (bytes55 272)).getD []
def plainMask : Nat := (2 ^ 4608 - 1) / 3
def movedMask : Nat := os.foldl (fun n o => if o ≤ 256 then n - 2 ^ (18 * (256 - o)) else n + 2 ^ (18 * (512 - o))) plainMask

/-- The key is zero except for a bit of byte p. -/
def key (p : Nat) : Bytes := (zeros 2560).set p 1
def mask (p j : Nat) : Nat := if p = 128 ∧ j = 0 then movedMask else plainMask
@[reducible] def world (p : Nat) : Perm := giving (mask p 0)
/-- The bytes of K, the first byte of s₁, and none. -/
def spots : List Nat := List.range' 32 32 ++ [128, 2560]

/-- What the proof uses of the round function. -/
structure Gives [Perm] (p : Nat) : Prop where
  matrix : ∀ r < 4, ∀ s < 4, Hash.states (168, 0x1f, zeros 32 ++ integerToBytes s 1 ++ integerToBytes r 1) = fun _ => blank
  other : ∀ m ∈ [part (key p) 32 32 ++ zeros 32 ++ zeros 64, zeros 64 ++ zeros 768, bytes55 32, []], Hash.states (136, 0x1f, m) = fun _ => fives
  masks : ∀ j < 4, little (spongeTake 136 0x1f (bytes55 64 ++ integerToBytes j 2) 576) = mask p j

theorem stays {N} {a : State} (e : a = fives ∨ a = blank) : ∀ n, Nat.repeat (@permute (giving N)) n a = a
  | 0 => rfl
  | n + 1 => by rw [Nat.repeat, stays e n, permute_rounds]; rcases e with rfl | rfl <;> rfl

theorem gives {p} (hp : p ∈ spots) : @Gives (world p) p := by
  have a := (by decide +kernel : ∀ p ∈ spots,
    (∀ r < 4, ∀ s < 4, @absorb (world p) 168 (pad 168 0x1f (zeros 32 ++ integerToBytes s 1 ++ integerToBytes r 1)) = blank) ∧
    ∀ m ∈ [part (key p) 32 32 ++ zeros 32 ++ zeros 64, zeros 64 ++ zeros 768, bytes55 32, []], @absorb (world p) 136 (pad 136 0x1f m) = fives) p hp
  have b := (by decide +kernel : ∀ p ∈ [128, 0], ∀ j < 4,
    little (@spongeTake (world p) 136 0x1f (bytes55 64 ++ integerToBytes j 2) 576) = mask p j) (if p = 128 then 128 else 0) (by split <;> simp)
  rw [world, show mask (if p = 128 then 128 else 0) = mask p by funext j; by_cases c : p = 128 <;> simp [mask, c]] at b
  exact @Gives.mk (world p) p (fun r hr s hs => funext fun n => (congrArg _ (a.1 r hr s hs)).trans (stays (.inr rfl) n))
    (fun m hm => funext fun n => (congrArg _ (a.2 m hm)).trans (stays (.inl rfl) n)) b

theorem parts : ∀ p ∈ spots, part (key p) 0 32 = zeros 32 ∧ (∀ j < 8, little (part (key p) (128 + 96 * j) 96) = if p = 128 ∧ j = 0 then 1 else 0) ∧
    ∀ i < 4, little (part (key p) (896 + 416 * i) 416) = 0 := by decide +kernel

theorem shake_fives [Perm] {m} (e : Hash.states (136, 0x1f, m) = fun _ => fives) (n : Nat) : take (shake256 m) n = bytes55 n := by
  refine List.ext_getElem (by simp [take, bytes55]) fun i _ _ => ?_
  simp only [take, List.getElem_map, List.getElem_range, bytes55, List.getElem_replicate]
  exact (congrArg (byte · _) (congrFun e _)).trans ((by decide +kernel : ∀ j < 136, byte fives j = 0x55) _ (Nat.mod_lt _ (by decide)))

theorem shake_blank [Perm] {m} (e : Hash.states (168, 0x1f, m) = fun _ => blank) (n : Nat) : take (shake128 m) n = zeros n := by
  refine List.ext_getElem (by simp [take, zeros]) fun i _ _ => ?_
  simp only [take, List.getElem_map, List.getElem_range, zeros, List.getElem_replicate]
  exact (congrArg (byte · _) (congrFun e _)).trans ((by decide +kernel : ∀ j < 168, byte blank j = 0) _ (Nat.mod_lt _ (by decide)))

def short (p j i : Nat) : Int := if p = 128 ∧ j = 0 ∧ i = 0 then 1 else 2
def times (f : Nat → Int) (k : Nat) : Int :=
  (os.map fun o => if o + k < 256 then -f (o + k) else if o + k < 512 then f (o + k - 256) else -f (o + k - 512)).sum
def zed (p j k : Nat) : Int := 131072 - (digit 18 (mask p j) k : Nat) + times (short p j) k

theorem numbers : challenge 39 (bytes55 272) = some os ∧ (ballWalk 39 (bytes55 272)).1 = 256 ∧
    (∀ k < 256, zed 128 0 k = zed 0 0 k ∧ (zed 0 0 k).natAbs < 130994 ∧ (times (fun _ => 4096) k).natAbs < 90000) ∧
    w1Encode mldsa44 ((List.range mldsa44.k).map fun _ => (0 : Poly).map (highBits mldsa44.γ2)) = zeros 768 ∧
    (∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) ∧ os.length = 39 ∧ fill [] (triples (zeros (3 * 256))) = List.replicate 256 0 ∧ 256 ≤ (triples (zeros 1008)).length := by
  decide +kernel

end PQ.Tells
