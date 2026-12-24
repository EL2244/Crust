import Aggregate.Circuit.Proof.Slot.Helpers
import Aggregate.Unregistered.Proof.Key.WideKey
open Aggregate.Circuit.Ring

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Use

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Rounds.Shake Aggregate.Circuit.Unregistered.Wit Aggregate.Circuit.Unregistered.Wide

attribute [local irreducible] keccakF

def packB (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => 2 ^ 8 * packB f n (k + 1) + f k

theorem packB_bit (f : ℕ → ℕ) (hf : ∀ p, f p < 256) : ∀ n k i,
    (packB f n k).testBit i = (decide (i / 8 < n) && (f (k + i / 8)).testBit (i % 8))
  | 0, _, i => by simp [packB]
  | n + 1, k, i => by
    rw [packB, Nat.testBit_two_pow_mul_add _ (hf k)]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
    · rw [packB_bit f hf n (k + 1) (i - 8), show k + 1 + (i - 8) / 8 = k + i / 8 by omega,
        show (i - 8) % 8 = i % 8 by omega]
      congr 1
      exact decide_eq_decide.2 (by omega)

def padN (len : ℕ) (g : ℕ → ℕ) (p : ℕ) : ℕ :=
  (if p < len then g p else if p = len then 0x1F else 0) ^^^ (if p + 1 = 136 * (len / 136 + 1) then 0x80 else 0)

def absorbN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => force (absorbN f k) fun s => force (s ^^^ packB f 136 (136 * k)) (roundsF RC)

theorem absorbN_eq (m : List Octet) : ∀ k ≤ nBlocks m,
    absorbLanes ((List.range k).map fun b (l : Fin 17) => laneOf (padBytes m) (17 * b + l.val)) =
      bitsOf (view (absorbN (padByte m) k))
  | 0, _ => by
    funext x y s
    rw [view_bit]
    simp [absorbLanes, zeroSt, absorbN]
  | k + 1, h => by
    have ih := absorbN_eq m k (by omega)
    unfold absorbLanes at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_singleton, List.foldl_cons, List.foldl_nil,
      absorbN, force_eq, force_eq, roundsF_eq, ← keccak_eq rfl, absorbBlock]
    congr 1
    funext x y s
    have hx := x.isLt; have hy := y.isLt; have hs := s.isLt
    rw [view_bit, view_bit, Nat.testBit_xor, packB_bit _ (padByte_lt m)]
    congr 1
    split_ifs with g
    · rw [laneOf_getLsbD _ _ _ hs, padBytes_getD _ _ (by simp only; omega), decide_eq_true (by omega), Bool.true_and]
      rw [show (64 * (5 * y.val + x.val) + s.val) % 8 = s.val % 8 by omega,
        show 136 * k + (64 * (5 * y.val + x.val) + s.val) / 8 = 8 * (17 * k + (x.val + 5 * y.val)) + s.val / 8 by omega]
    · rw [decide_eq_false (by omega), Bool.false_and]

theorem absorbed {m : List Octet} {len : ℕ} {g : ℕ → ℕ} (hl : m.length = len) (hg : ∀ p < len, (m.getD p 0).val = g p) :
    absorbLanes (padLanes m) = bitsOf (view (absorbN (padN len g) (len / 136 + 1))) := by
  have e : padByte m = padN len g := by
    funext p
    unfold padByte padN nBlocks
    rw [hl]
    split_ifs with h <;> first | rfl | rw [hg p h]
  rw [padLanes, absorbN_eq m _ le_rfl, e, nBlocks, hl]

def bytesN (s n : ℕ) : List Octet := lanesBytes (fun l => BitVec.ofNat 64 (s >>> (64 * l))) n

theorem bytesN_eq (s n : ℕ) (hn : n ≤ 25) : lanesBytes (stLanes (bitsOf (view s))) n = bytesN s n := by
  refine lanesBytes_congr fun l hl => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [stLanes_getLsbD _ _ _ (by omega) hi, bitsOf, view]
  simp only [Nat.mod_add_div]

def ct0 : List Octet :=
  [237, 227, 127, 245, 20, 109, 76, 130, 34, 128, 121, 141, 179, 220, 52, 95, 13, 197, 137, 70, 111, 194, 100, 65, 169,
    167, 207, 174, 128, 49, 115, 190, 72, 85, 36, 161, 224, 154, 96, 130, 196, 168, 40, 180, 23, 145, 229, 182]

def ctTest : ℕ := force (absorbN (padN 832 fun _ => 0) 7) fun s => if bytesN s 6 = ct0 then 1 else 0

def sibTest : ℕ :=
  force (absorbN (padN 48 fun p => (ct0.getD p 0).val) 1) fun a => force (roundsF RC a) fun b =>
    if (Ball.sampleInBall (bytesN a 17 ++ bytesN b 16)).isSome = true then 1 else 0

theorem ct_run : ctTest = 1 := by decide +kernel
theorem sib_run : sibTest = 1 := by decide +kernel

theorem ct_zero : shake256 (bytesToBits (List.replicate 832 0)) 48 = ct0 := by
  have h := ct_run
  rw [ctTest, force_eq] at h
  rw [shake256_lanes _ (by norm_num), show (48 : ℕ) = 8 * 6 from rfl, lanesBytes_take _ (by norm_num),
    absorbed (len := 832) (g := fun _ => 0) List.length_replicate fun p hp => by rw [List.getD_replicate _ hp]; rfl,
    bytesN_eq _ _ (by norm_num)]
  by_contra g
  rw [if_neg g] at h
  exact absurd h (by norm_num)

theorem sib_zero : ∃ c, sibCap shake256 264 (shake256 (bytesToBits (List.replicate 832 0)) 48) = some c := by
  have h := sib_run
  rw [sibTest, force_eq, force_eq, roundsF_eq] at h
  rw [ct_zero, sibCap, Circ.Slot.shake256_264, absorbed (len := 48) (g := fun p => (ct0.getD p 0).val) rfl fun _ _ => rfl,
    keccak_eq rfl, bytesN_eq _ _ (by norm_num), bytesN_eq _ _ (by norm_num), ← Option.isSome_iff_exists]
  by_contra g
  rw [if_neg g] at h
  exact absurd h (by norm_num)

end Aggregate.Circuit.Unregistered.Use
