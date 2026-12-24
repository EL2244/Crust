import Aggregate.Honest.Statement.PairsTest
import Aggregate.Outer.Proof.Fields.Irreducible
/-! # Counters on bits

Powers and carry-less products read a number bit by bit, up to a count. No number that their callers pass has a bit beyond it. -/
namespace Aggregate.Counters
open Honest.Reg

theorem power_room (q : ℕ) : ∀ (f g r b e : ℕ), e < 2 ^ f → e < 2 ^ g → power q f r b e = power q g r b e
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, _, _, _, h, _ | _ + 1, 0, _, _, _, _, h => by simp [power, show _ = 0 from Nat.lt_one_iff.1 h]
  | f + 1, g + 1, r, b, e, h, h' => by
    rw [pow_succ] at h h'
    simp only [power]
    rw [power_room q f g _ _ (e / 2) (by omega) (by omega)]

theorem total_le (f w : ℕ → ℕ) (h : ∀ b, f b ≤ w b) : ∀ n t, total f n t ≤ total w n t
  | 0, _ => le_rfl
  | n + 1, t => (total_le f w h n _).trans (by
      have mono : ∀ m {a b : ℕ}, a ≤ b → total w m a ≤ total w m b := by
        intro m; induction m with
        | zero => exact id
        | succ m ih => exact fun l => ih (Nat.add_le_add_right l _)
      exact mono n (Nat.add_le_add_left (h n) t))

/-- An exponent under 2^24 gives the same power at each count from 24 bits on. The exponent of each point is under 2^24, and so is
that of each of the 44 power columns, and of up to 44 columns of a tree over pairs with 2^6 or 2^8 slots. -/
theorem power_same :
    (∀ q k r b e, e < 2 ^ 24 → power q (24 + k) r b e = power q 24 r b e) ∧
    (∀ h i y : ℕ, i / 2 ^ 9 % 512 + total (fun b => if y.testBit b then 2 ^ (12 - b) else 0) 13 0 * ((prime h - 1) / 8192) < 2 ^ 24) ∧
    (∀ j < 44, exponent j < 2 ^ 24) ∧
    ∀ S : Pair.Shape, S.ln = 6 ∨ S.ln = 8 → ∀ j < 44, Pair.exponent S j < 2 ^ 24 := by
  refine ⟨fun q k r b e h => power_room q _ _ r b e (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) h, fun h i y => ?_,
    fun j _ => by unfold exponent; split_ifs <;> omega,
    fun S h j _ => by unfold Pair.exponent; rcases h with e | e <;> rw [e] <;> split_ifs <;> omega⟩
  have a : total (fun b => if y.testBit b then 2 ^ (12 - b) else 0) 13 0 ≤ 8191 :=
    (total_le _ (fun b => 2 ^ (12 - b)) (fun b => by split <;> simp) 13 0).trans (by decide)
  have := Nat.mul_le_mul a (show (prime h - 1) / 8192 ≤ 1023 by unfold prime; split <;> norm_num)
  omega

theorem clmul_zero : ∀ f a acc, Circuit.clmul f a 0 acc = acc
  | 0, _, _ => rfl
  | f + 1, _, _ => by simp [Circuit.clmul, clmul_zero f]
/-- A factor under `2 ^ f` gives the same product at each count from `f` bits on. -/
theorem clmul_same (k : ℕ) : ∀ f a b acc, b < 2 ^ f → Circuit.clmul (f + k) a b acc = Circuit.clmul f a b acc
  | 0, a, b, acc, h => by rw [Nat.lt_one_iff.1 h, clmul_zero, clmul_zero]
  | f + 1, a, b, acc, h => by
    rw [pow_succ] at h
    rw [Nat.add_right_comm, Circuit.clmul, Circuit.clmul, clmul_same k f _ _ _ (by omega)]
end Aggregate.Counters
