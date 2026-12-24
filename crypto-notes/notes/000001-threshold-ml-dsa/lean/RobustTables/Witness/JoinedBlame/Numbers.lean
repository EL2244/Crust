import RobustTables.Witness.JoinedBlame.Met

/-! # Blame with joined accounts: the bounds at the proved counts -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
open MoulinCores (bits)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {θ : Name → List J.Bundle}

/-- **At the cap of proofs/frazil-robust.md the added term passes 1.** At `L = 2^64` the term `L · toll` of `JoinedFoul` is at least 1 from `h' + 52 m = 2^63` on. -/
theorem joined_cap_of_text {d} {U : Sets p.Party p.f} {Γ} (h : Met p d X) (s : KnitFits J θ C U Γ 64) (h' m : ℕ) (le : 2 ^ 63 ≤ h' + 52 * m) :
    (1 : ℝ) ≤ (2 ^ 64 : ℕ) * J.toll C (bits 256) (bits 256) h' m := by
  have b := bits_nat 256
  push_cast at b
  have f0 : 0 ≤ J.Y.fooled := sum_nonneg fun _ _ => by positivity
  have le : (2 : ℝ) ^ 63 ≤ h' + 52 * m := by exact_mod_cast le
  have b0 : 0 ≤ bits 256 := by rw [b]; positivity
  have : 1 / 2 ^ 64 ≤ (((h' + m : ℕ) : ℝ) + 17 * ((1 + 2) * m : ℕ)) / 2 ^ 127 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
  have one : 1 / 2 ^ 64 ≤ X.slip (bits 256) (h' + m) ((1 + 2) * m) := by
    rw [slip_eq h.laid.field, add_assoc, add_assoc]
    exact this.trans (le_add_of_nonneg_right (by positivity))
  have r : 0 ≤ J.R.price C (h' + m) ((1 + 2) * m) := by unfold Course.price; positivity
  have t : 1 / 2 ^ 64 ≤ J.toll C (bits 256) (bits 256) h' m := by
    simp only [Joint.toll, s.most]
    exact one.trans (le_add_of_nonneg_left (by positivity))
  push_cast
  nlinarith
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
/-- **The proved counts,** among 25 holders at 5 levels, 6 replies in a run and 200 items in a batch, for cheaters that make no call. A step has 954,956 calls of oracles and 1,393,329 other
moves. So `2^64` steps bring `h' + 52 m` between `2^90` and `2^91`, and `36 n` times this sum passes `2^127` between `2^47` and `2^48` steps. -/
theorem joined_counts_per_step (hN : p.N = 25) (hd : J.Y.deep = 5) :
    (∀ n, BothCounts.total J.toJoint 6 ⟨0, 0, 1, 0⟩ n 200 = 1074 + n * 954956 ∧ BothCounts.total J.toJoint 6 ⟨0, 0, 0, 1⟩ n 200 = 1874 + n * 1393329) ∧
    let s (n : ℕ) := BothCounts.total J.toJoint 6 ⟨0, 0, 1, 0⟩ n 200 + 52 * BothCounts.total J.toJoint 6 ⟨0, 0, 0, 1⟩ n 200
    2 ^ 90 < s (2 ^ 64) ∧ s (2 ^ 64) < 2 ^ 91 ∧ 36 * 2 ^ 47 * s (2 ^ 47) < 2 ^ 127 ∧ 2 ^ 127 < 36 * 2 ^ 48 * s (2 ^ 48) := by
  have e (n) : BothCounts.total J.toJoint 6 ⟨0, 0, 1, 0⟩ n 200 = 1074 + n * 954956 ∧ BothCounts.total J.toJoint 6 ⟨0, 0, 0, 1⟩ n 200 = 1874 + n * 1393329 := by
    simp [BothCounts.total, BothCounts.wider, BothCounts.lap, SwornCounts.judging, Counts.Price.turn, hN, hd]
  refine ⟨e, ?_⟩
  simp only [e]
  norm_num
set_option exponentiation.threshold 600 in
/-- **The terms at `2^85` calls and moves,** which cover the proved counts of `2^64` steps among 25 holders, are under `2^-36`. -/
theorem joined_toll_at_steps {d} {U : Sets p.Party p.f} {Γ} (h : Met p d X) (hf : p.f ≤ 8) (s : KnitFits J θ C U Γ 64) : J.toll C (bits 256) (bits 256) (2 ^ 85) (2 ^ 85) < bits 36 := by
  have a := bits_nat 36; have b := bits_nat 256; have c := bits_nat 248; have e := bits_nat 123
  have f := joined_fooled_small h s
  push_cast at a b c e
  have u := slip_eq h.laid.field (2 ^ 85 + 2 ^ 85) ((1 + 2) * 2 ^ 85)
  have r : J.R.price C (2 ^ 85 + 2 ^ 85) ((1 + 2) * 2 ^ 85) ≤ bits 123 :=
    (price_mono J.R C s.ok.least (by norm_num) (by norm_num)).trans (Run.price_le J.R C (by rw [h.ok.holders.1]; omega) s.run.least.1.ge s.run.digests.ge)
  have : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  simp only [Joint.toll, s.most]
  rw [s.caps.2.2.1, s.digests.1, s.digests.2, s.run.least.1, s.run.digests, u, a, b]
  rw [c] at f
  rw [e] at r
  push_cast at r ⊢
  nlinarith

end RobustTables.Witness.Knitted
