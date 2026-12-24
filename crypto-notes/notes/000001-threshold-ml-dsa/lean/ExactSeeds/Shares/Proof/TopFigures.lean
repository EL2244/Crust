import ExactSeeds.Shares.Statement.Completes
/-! The figures at the sizes of the design. -/
noncomputable section
namespace ExactSeeds.Shares.Proof
open Classical Finset Function Common Engine

theorem perCall_le {Γ : Profile} {G : Engine Γ} (h : G.Sized) : G.perCall ≤ 14 / 2 ^ 256 + 14 / 1021 ^ 26 + 2 / 8380417 ^ 11 := by
  have two : (2 : ℝ) ^ 256 ≤ Fintype.card (G.K .two) := by exact_mod_cast h.two
  unfold perCall
  rw [h.short, h.long, q]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  gcongr
theorem perCall : PerCall := fun _ _ h => (perCall_le h).trans_lt (by norm_num)
set_option exponentiation.threshold 600 in
theorem runsBound : RunsBound := by
  intro Γ G n h calls offers tests approvals
  refine ⟨fun c => ?_, ?_⟩
  · cases c
    · exact le_trans (by norm_num [q]) h.two
    · exact le_trans (by norm_num [q]) h.short.ge
    · exact h.long.ge
  have all : G.all n ≤ (2 + 2 * 2 ^ 16) * 2 ^ 128 + 2 ^ 128 := by
    have := h.most
    unfold Engine.all
    gcongr
  have all' : (G.all n : ℝ) ≤ (2 + 2 * 2 ^ 16) * 2 ^ 128 + 2 ^ 128 := by exact_mod_cast all
  have calls' : (n.calls : ℝ) ≤ 2 ^ 128 := by exact_mod_cast calls
  have tests' : (n.tests : ℝ) ≤ 2 ^ 100 := by exact_mod_cast tests
  have approvals' : (n.approvals : ℝ) ≤ 2 ^ 100 := by exact_mod_cast approvals
  have per := perCall_le h
  have pos : 0 ≤ G.perCall := by unfold Engine.perCall; positivity
  have : G.bound n (q ^ 11) ≤ 3 * ((2 + 2 * 2 ^ 16) * 2 ^ 128 + 2 ^ 128) ^ 2 / 2 ^ 512 + 2 ^ 100 / 8380417 ^ 11 +
      2 ^ 128 * (14 / 2 ^ 256 + 14 / 1021 ^ 26 + 2 / 8380417 ^ 11) + 2 ^ 100 / 2 ^ 256 := by
    unfold bound
    rw [h.digest, h.mac, q]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  exact this.trans_lt (by norm_num)
end ExactSeeds.Shares.Proof
