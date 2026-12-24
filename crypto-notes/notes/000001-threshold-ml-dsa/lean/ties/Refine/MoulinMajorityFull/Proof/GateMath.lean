import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Online
/-! # The test value of an attempt as a sum of public factors times shares -/
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Gate
open Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)

def onCross (c : Chal) (k : ℕ) : Fp := -12 * (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k)
def onGram (c : Chal) (k : ℕ) : Fp := (-12 * (if k = 0 then 1 else 2) * nth (Shared.Gauss.times c (conj c)) k : ℤ)
def factor (r : Row) (c : Chal) (d : ℕ → Fp) (n : ℕ) : Fp :=
  if n < 2816 then onCross c (n % 256) * scaleOf r (n / 256) * slot d (n / 256) (255 - n % 256)
  else if n < 3072 then onCross c (n - 2816) else if n < 3200 then onGram c (n - 3072) else 1
/-- The 3,072 shares mod P that attempt τ keeps for its test value: the 2,816 slots of the transform of its nonce, and
then the 256 cross terms. -/
def gateOf (τ : ℕ) (o : OutputShares) (n : ℕ) : Fp :=
  if n < 2816 then slot (fun g => (o (.nonce τ) g).1) (n / 256) (n % 256) else (o (.cross τ) (n - 2816)).1

theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (b : ℕ) :
    ∑ n ∈ range (256 * b), f n = ∑ i ∈ range b, ∑ k ∈ range 256, f (256 * i + k) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ b]

theorem gvPoint_eq {G : Setup} (t : MoulinMajority.Task G) (d : ℕ → Fp) (c : Chal) (τ : ℕ) (o : OutputShares) : testShare t d c τ o =
    ∑ n ∈ range 3072, factor t.row c d n * gateOf τ o n +
      ∑ k ∈ range 128, factor t.row c d (3072 + k) * (o .key (2816 + k)).1 + factor t.row c d 3200 * (o (.noise τ) 0).1 := by
  have nx : ∑ n ∈ range 2816, factor t.row c d n * gateOf τ o n = ∑ k ∈ range 256, onCross c k *
      ∑ b ∈ range 11, scaleOf t.row b * slot d b (255 - k) * slot (fun g => (o (.nonce τ) g).1) b k := by
    rw [show 2816 = 256 * 11 from rfl, sum_blocks, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.1 hk; have := mem_range.1 hb
    rw [factor, gateOf, if_pos (by omega), if_pos (by omega), show (256 * b + k) % 256 = k by omega,
      show (256 * b + k) / 256 = b by omega]
    ring
  have u : ∑ k ∈ range 256, factor t.row c d (2816 + k) * gateOf τ o (2816 + k) =
      ∑ k ∈ range 256, onCross c k * (o (.cross τ) k).1 := sum_congr rfl fun k hk => by
    have := mem_range.1 hk
    rw [factor, gateOf, if_neg (by omega), if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have gm : ∑ k ∈ range 128, factor t.row c d (3072 + k) * (o .key (2816 + k)).1 =
      ∑ k ∈ range 128, onGram c k * (o .key (2816 + k)).1 := sum_congr rfl fun k hk => by
    have := mem_range.1 hk
    rw [factor, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [show 3072 = 2816 + 256 from rfl, sum_range_add, nx, u, show 2816 + 256 = 3072 from rfl, gm, ← sum_add_distrib,
    show factor t.row c d 3200 = 1 from rfl, one_mul]
  simp only [testShare, onCross, onGram, mul_add, add_comm]
end Refine.MoulinMajorityFull.Gate
