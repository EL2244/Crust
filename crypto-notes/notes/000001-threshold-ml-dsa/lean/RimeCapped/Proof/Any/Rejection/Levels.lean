import RimeCapped.Proof.Any.Rejection.Claims
import RimeCapped.Proof.Rejection.Levels
/-! # Means over a uniform set and the challenge of a fresh value, on good rests -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Real Common Row
open Reject (chal sets_le pairMean pairMean_mono pairMean_add pairMean_const pairMean_sum pairMean_ind level_mem le_levels nu_nonneg)
open scoped ENNReal
variable {G : Sharing} {κ : Choice}
attribute [local irreducible] Ball

/-- ψ for h signers does not fall up to ν_Z, and is not negative there. -/
theorem psi_mono (P : Prices) (F : RimeCapped.Fit G.ρ κ) (h : ℕ) :
    MonotoneOn (psi G κ h) (Set.Icc 0 (G.ρ.level G.ρ.Z)) ∧ 0 ≤ psi G κ h 0 := by
  obtain ⟨f, f0⟩ := (P G.ρ κ F).1 (κ.flagCost G.ρ.M) (by simp)
  obtain ⟨r, -⟩ := (P G.ρ κ F).1 (κ.releaseCost G.ρ.M) (by simp)
  obtain ⟨M, -, R, -⟩ := F.orders
  have M0 : 0 ≤ 1 / G.ρ.M ^ h := by positivity
  have M1 : 0 ≤ 1 - 1 / G.ρ.M ^ h := sub_nonneg.2 ((div_le_one (by positivity)).2 (one_le_pow₀ M.le))
  have R0 : 0 ≤ h * κ.R := by positivity
  refine ⟨fun a ha b hb l => ?_, ?_⟩
  · have := f ha hb l; have := r ha hb l
    unfold psi; dsimp only; gcongr
  · have a := one_le_exp (mul_nonneg R0 f0)
    have b := one_le_exp (add_nonneg (mul_nonneg R0 f0) (mul_nonneg R0 (le_max_right (κ.releaseCost G.ρ.M 0 - κ.Γ0) 0)))
    unfold psi; dsimp only; nlinarith
attribute [local irreducible] chal nu
theorem levels_of (P : Prices) : Levels := by
  intro G κ ℓ F' g key hg good S l hl
  have F := F'.row.1
  obtain ⟨rates, top⟩ := good l (mem_sdiff.1 hl).2 S (mem_sdiff.1 hl).1
  generalize key.rest l S = x at rates top
  have ball {I : Places G.ρ.m} {c : Challenge} (a : G.ρ.admits I c) : c ∈ Ball := (F.passes c (F.admits I c a).1).1
  have e0 : (0 : ℝ) ≤ 1 + 1 / 2 ^ 74 := by positivity
  refine ⟨?_, fun h h1 => ?_⟩
  · refine (sets_le hg (fun y => ind (Over x (G.ρ.level G.ρ.Z) y)) fun y hy => ind_neg fun o => hy (ball o.1)).trans ?_
    rw [pairMean_ind F.sizes.2.2.1, ENNReal.ofReal_mul e0]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal top) _
  obtain ⟨mono, zero⟩ := psi_mono P F h
  have step (z : ℕ) (hz : z ∈ range G.ρ.Z) : 0 ≤ psi G κ h (G.ρ.level (z + 1)) - psi G κ h (G.ρ.level z) := sub_nonneg.2
    (mono (level_mem F (mem_range.1 hz).le) (level_mem F (mem_range.1 hz)) (F.levels.2 z (mem_range.1 hz)).1)
  have first : 0 ≤ psi G κ h (G.ρ.level 0) := zero.trans (mono ⟨le_rfl, (level_mem F le_rfl).1⟩ (level_mem F G.ρ.Z.zero_le) F.levels.1)
  have rate (z : ℕ) (hz : z ∈ range G.ρ.Z) : 0 ≤ κ.p z := (F.levels.2 z (mem_range.1 hz)).2.1.le
  have rest := sum_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz)
  have hR : 0 < h * κ.R := mul_pos (Nat.cast_pos.2 h1) (zero_lt_one.trans F.orders.2.2.1)
  refine ⟨?_, div_nonneg (add_nonneg first rest) hR.le⟩
  let Φ (y : Places G.ρ.m × Challenge) : ℝ≥0∞ := ind (G.ρ.admits y.1 y.2) * (.ofReal (psi G κ h (G.ρ.level 0)) + ∑ z ∈ range G.ρ.Z,
    .ofReal (psi G κ h (G.ρ.level (z + 1)) - psi G κ h (G.ρ.level z)) * ind (Over x (G.ρ.level z) y))
  have below (I : Places G.ρ.m) : psiMean κ h g x I ≤ mean (unif Out) fun o => Φ (I, chal g o) := mean_mono _ fun o _ => by
    dsimp only [Φ]
    split_ifs with c
    · rw [ind_pos c.1, one_mul]
      refine (ENNReal.ofReal_le_ofReal (le_levels mono (nu_nonneg ..) G.ρ.Z (fun z => level_mem F) (fun z hz => (F.levels.2 z hz).1) c.2)).trans
        (ENNReal.ofReal_add_le.trans (add_le_add_right ?_ _))
      rw [ENNReal.ofReal_sum_of_nonneg fun z hz => by split_ifs; exacts [step z hz, le_rfl]]
      refine sum_le_sum fun z _ => ?_
      split_ifs with d
      · rw [ind_pos (show Over x (G.ρ.level z) (I, chal g o) from And.intro c.1 d), mul_one]
      · simp
    · exact zero_le
  refine (ENNReal.div_le_div_right (sum_le_sum fun I _ => below I) _).trans
    ((sets_le hg Φ fun y hy => mul_eq_zero_of_left (ind_neg fun o => hy (ball o)) _).trans ?_)
  rw [ENNReal.ofReal_mul e0]
  refine mul_le_mul_right ((pairMean_mono fun y => mul_le_of_le_one_left' (ind_le_one _)).trans ?_) _
  rw [pairMean_add, pairMean_sum, bracket, mul_div_cancel₀ _ hR.ne', ENNReal.ofReal_add first rest,
    ENNReal.ofReal_sum_of_nonneg fun z hz => mul_nonneg (rate z hz) (step z hz)]
  refine add_le_add (pairMean_const _) (sum_le_sum fun z hz => ?_)
  rw [pairMean_ind F.sizes.2.2.1, ENNReal.ofReal_mul (rate z hz), mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (rates z (mem_range.1 hz))) _
end RimeCapped.Any.Teams
