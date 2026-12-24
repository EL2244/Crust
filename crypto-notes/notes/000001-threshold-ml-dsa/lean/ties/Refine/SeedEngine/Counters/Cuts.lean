import Refine.SeedEngine.Proof.Program.Closed.Check.Counts
/-! # The counts of blocks end by themselves -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build

theorem cuts_steps : ∀ j k left n : ℕ, n ≤ 2 ^ j → cuts (j + k) left n = cuts j left n
  | 0, 0, _, _, _ => rfl
  | 0, k + 1, left, n, h => if_neg (by simpa using h)
  | j + 1, k, left, n, h => by
    rw [Nat.add_right_comm, cuts, cuts]
    split
    · have s := cutIn_spec ‹_› left
      rw [cuts_steps j k _ _ ((upto_le_iff (by omega)).2 (h.trans (by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ s.1)))]
    · rfl
/-- **Counts of blocks.** From up to 2^64 entries, each number of steps from 64 on gives the same counts. -/
theorem cuts_same (k left n : ℕ) (h : n ≤ 2 ^ 64) : cuts (64 + k) left n = cuts 64 left n := cuts_steps 64 k left n h
open Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
/-- The block counts of a check, with at most k steps after the first levels. -/
def blocksUnder (k : ℕ) (P : Plan) (small whole : Ring) (pack levels : ℕ) : List ℕ :=
  let n := if small = .Large then 0 else productsIn P small pack
  let w := productsIn P whole 1 + starsIn P small + if small = .Large then productsIn P small pack else 0
  let b := if n = 0 ∧ w < 8 then w + 1 else 8
  if P.parties.folds ∧ 0 < n + w then
    if Splits P small whole pack then b :: 8 :: cuts k (levels - 2) (pack * upto (upto n b) 8 + upto (upto (w + 1) b) 8)
    else b :: cuts k (levels - 1) (pack * upto n b + upto (w + 1) b)
  else []
/-- **Built programs.** Their block counts are the same at each number of steps from 64 on. -/
theorem blocksIn_same {c : Program} {n : ℕ} (h : Built c n) (small whole : Ring) {pack : ℕ} (hp : 0 < pack ∧ pack ≤ 256) (levels k : ℕ) :
    blocksIn c.plan small whole pack levels = blocksUnder (64 + k) c.plan small whole pack levels := by
  obtain ⟨g1, g2⟩ := counts_le h.sound small whole hp.1
  simp only [blocksIn, blocksUnder]
  generalize (if small = .Large then 0 else productsIn c.plan small pack) = g at *
  generalize (productsIn c.plan whole 1 + starsIn c.plan small + if small = .Large then productsIn c.plan small pack else 0) = w at *
  have hb : 0 < if g = 0 ∧ w < 8 then w + 1 else 8 := by split <;> omega
  generalize (if g = 0 ∧ w < 8 then w + 1 else 8) = b at *
  have u1 := (upto_le g hb).trans g1
  have u2 : upto (w + 1) b ≤ 3 * n + 1 := (upto_le _ hb).trans (by omega)
  rw [cuts_same _ _ _ (rest_le' h.sound hp.2 u1 u2),
    cuts_same _ _ _ (rest_le' h.sound hp.2 ((upto_le _ (by norm_num)).trans u1) ((upto_le _ (by norm_num)).trans u2))]
end Refine.SeedEngine.Batch.Build
