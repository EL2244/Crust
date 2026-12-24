import Aggregate.Circuit.Statement.Gates

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

theorem gb_xor (a b : WordExpr) (z : ℕ → W) (i : ℕ) :
    ((a ^^^ b).eval z).getLsbD i = ((a.eval z).getLsbD i ^^ (b.eval z).getLsbD i) := by
  rw [eval_xor, BitVec.getLsbD_xor]

theorem gb_mask (e : WordExpr) (m : W) (z : ℕ → W) (i : ℕ) :
    ((e.mask m).eval z).getLsbD i = ((e.eval z).getLsbD i && m.getLsbD i) := by
  rw [eval_mask, BitVec.getLsbD_and]

theorem gb_rot (e : WordExpr) (r : ℤ) (z : ℕ → W) (i : ℕ) (hi : i < 64) :
    ((e.rot r).eval z).getLsbD i = (e.eval z).getLsbD ((i + (64 - (r % 64).toNat % 64)) % 64) := by
  rw [eval_rot, getLsbD_rotl _ _ _ hi]

theorem gb_wd (j : ℕ) (z : ℕ → W) (i : ℕ) : ((wd j).eval z).getLsbD i = (z j).getLsbD i := by
  rw [eval_wd]

theorem gb_kc (c : W) (z : ℕ → W) (i : ℕ) : ((kc c).eval z).getLsbD i = c.getLsbD i := by
  rw [eval_kc]

theorem gb_sp (j b : ℕ) (m : W) (z : ℕ → W) (i : ℕ) :
    ((sp j b m).eval z).getLsbD i = ((z j).getLsbD b && m.getLsbD i) := by
  rw [eval_sp]; split_ifs with h <;> simp [h]

theorem AndW.ok_push_iff (a b c : WordExpr) (m : W) (z : ℕ → W) :
    AndW.Ok (a.mask m, b.mask m, c.mask m, m) z ↔
      ∀ i < 64, m.getLsbD i = true → ((a.eval z).getLsbD i && (b.eval z).getLsbD i) = (c.eval z).getLsbD i := by
  unfold AndW.Ok
  simp only [eval_mask]
  constructor
  · intro h i hi hm
    have := congrArg (fun x : W => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, hm, Bool.and_true] at this
    rw [← this]
  · intro h
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [BitVec.getLsbD_and]
    by_cases hm : m.getLsbD i = true
    · simp only [hm, Bool.and_true]; rw [← h i hi hm]
    · simp only [Bool.not_eq_true] at hm; simp [hm]

theorem low_getLsbD (n i : ℕ) (hi : i < 64) : (low n).getLsbD i = decide (i < n) := by
  unfold low
  split_ifs with h
  · simp only [ones, BitVec.getLsbD_allOnes, hi, decide_true]; symm; simp only [decide_eq_true_eq]; omega
  · rw [BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    rw [Nat.testBit_two_pow_sub_one]

end Aggregate.Circuit.Rounds.Circ
