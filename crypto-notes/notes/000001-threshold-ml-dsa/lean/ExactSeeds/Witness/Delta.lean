import ExactSeeds.Proof.Delta
/-! # The bound on the chance of an overflow is nearly met, and it needs all the slots -/
noncomputable section
namespace ExactSeeds.Witness
open ExactSeeds.Proof

theorem lt_low_rate (σ : Sorting 6) {c t : ℕ} (hc : σ.slots ≤ c)
    (h : t * 523383 ^ (6 * 256) + lowCount 631 523383 (6 * 256) c * 2 ^ 100 < 523383 ^ (6 * 256) * 2 ^ 100) :
    t / 2 ^ 100 < σ.rate (631 / 523383) := by
  have e : ((631 : ℕ) : ℝ) / (523383 : ℕ) = 631 / 523383 := by norm_num
  exact (e ▸ lt_tail_of (by decide) (by decide) h).trans_le (tail_le_rate σ hc (by norm_num) (by norm_num))

theorem lt_nonce_rate {n : ℕ} (σ : Sorting n) {c t : ℕ} (hc : σ.slots ≤ c)
    (h : t * 1048183 ^ (n * 256) + lowCount 631 1048183 (n * 256) c * 2 ^ 100 < 1048183 ^ (n * 256) * 2 ^ 100) :
    t / 2 ^ 100 < σ.rate (631 / 1048183) := by
  have e : ((631 : ℕ) : ℝ) / (1048183 : ℕ) = 631 / 1048183 := by norm_num
  exact (e ▸ lt_tail_of (by decide) (by decide) h).trans_le (tail_le_rate σ hc (by norm_num) (by norm_num))

/-- With at most 26, 17 and 15 slots, the sum of the chances of an overflow is above `2^-71`, whatever the caps. -/
theorem delta_floor (σ : Slots) (hw : σ.low.slots ≤ 26) (hk : σ.kept.slots ≤ 17) (hf : σ.fresh.slots ≤ 15) :
    1 / 2 ^ 71 < σ.delta := by
  have a := lt_low_rate σ.low (t := 269144044) hw (by decide +kernel)
  have b := lt_nonce_rate σ.kept (t := 98386033) hk (by decide +kernel)
  have c := lt_nonce_rate σ.fresh (t := 239509314) hf (by decide +kernel)
  refine lt_trans ?_ (add_lt_add (add_lt_add a b) c)
  norm_num

/-- The design's figure is positive, and the bound on it is within a factor of four thirds: `2^-71` does not serve. -/
theorem design_delta_floor : 1 / 2 ^ 71 < design.delta := delta_floor design le_rfl le_rfl le_rfl

/-- With one slot less in any part the bound fails, whatever the caps and the other parts. -/
theorem one_slot_less (σ : Slots) (h : σ.low.slots ≤ 25 ∨ σ.kept.slots ≤ 16 ∨ σ.fresh.slots ≤ 14) :
    1 / 2 ^ 69 < σ.delta := by
  have a := rate_nonneg σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have b := rate_nonneg σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have c := rate_nonneg σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  have e : ((2 ^ 31 : ℕ) : ℝ) / 2 ^ 100 = 1 / 2 ^ 69 := by norm_num
  rw [← e, Slots.delta]
  rcases h with h | h | h
  · have := lt_low_rate σ.low (t := 2 ^ 31) h (by decide +kernel); linarith
  · have := lt_nonce_rate σ.kept (t := 2 ^ 31) h (by decide +kernel); linarith
  · have := lt_nonce_rate σ.fresh (t := 2 ^ 31) h (by decide +kernel); linarith
end ExactSeeds.Witness
