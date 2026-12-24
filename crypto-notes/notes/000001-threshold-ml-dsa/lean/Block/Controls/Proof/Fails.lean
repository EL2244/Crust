import Common.KeyOnly.Proof.Fails
/-! # The stock signer's rate of failure, on one seed and one message -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Block.Controls
open Common Common.KeyOnly Classical Regularity LowBits Ladder
open scoped ENNReal
/-- The signer gives up. -/
def givesUp (n : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : Prog Bytes (fun _ => Out) Prop := (· = none) <$> Stock.sign call 55 n a s m
theorem givesUp_rare (rho : Rho) (m : Bytes) : mean (unif Mat) (fun A => mean Stock.key fun s =>
    lazy (fun _ => unif Out) (givesUp (2 ^ 17) (rho, A) s m) (fun _ => none) True) ≤ .ofReal (1 / 2 ^ 171) := by
  have heavy : mean (unif Mat) (fun A => mean Stock.key fun k => oneIf (¬ LowBits.Light (low (image A k)))) ≤
      .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal mostKeysLight)
    rw [← mean_oneIf, LowBits.mean_bind]
    exact congrArg _ (funext fun A => (LowBits.mean_map Stock.key (fun s => low (image A s)) fun t => oneIf (¬ LowBits.Light t)).symm)
  have one (A s) : lazy (fun _ => unif Out) (givesUp (2 ^ 17) (rho, A) s m) (fun _ => none) True ≤
      win World.rom.env.answer (do (← Stock.sign World.rom.hash 55 (2 ^ 17) (rho, A) s m).elim (pure True) fun σ => do
        pure (sampleInBall (← World.rom.hash σ.ct) = 0)) (fun _ => none) := by
    rw [← lawWith_random, givesUp, map_eq_pure_bind]
    refine (win_bind _ _ _ _).trans_le (le_trans (LowBits.mean_mono fun r => ?_) (win_bind _ _ _ _).ge)
    obtain ⟨_ | σ, T⟩ := r
    · exact (win_le_one _ _ _).trans_eq ((win_pure ..).trans (if_pos trivial)).symm
    · exact ((win_pure ..).trans (if_neg nofun)).trans_le zero_le
  have each (A : Mat) : mean Stock.key (fun s => lazy (fun _ => unif Out) (givesUp (2 ^ 17) (rho, A) s m) (fun _ => none) True) ≤
      mean Stock.key (fun k => oneIf (¬ LowBits.Light (low (image A k)))) + (oneIf (¬ fine A ≤ 1 / 2 ^ 190) +
        (.ofReal 0.999 ^ 2 ^ 17 + (2 ^ 17 : ℕ) * .ofReal (1 / 2 ^ 189))) := by
    rw [← LowBits.mean_const Stock.key (oneIf _ + _), ← LowBits.mean_add]
    refine mean_mono_on fun k hk => ?_
    by_cases light : LowBits.Light (low (image A k)); swap
    · exact (PMF.coe_le_one _ _).trans (le_trans (if_pos light).ge le_self_add)
    by_cases hA : fine A ≤ 1 / 2 ^ 190; swap
    · exact (PMF.coe_le_one _ _).trans (le_trans (if_pos hA).ge (le_self_add.trans le_add_self))
    exact ((one A k).trans (fail_key m (by norm_num) (rho, A) (short_key k hk) light hA)).trans (le_add_self.trans le_add_self)
  refine (LowBits.mean_mono each).trans ?_
  rw [LowBits.mean_add, LowBits.mean_add, LowBits.mean_const]
  refine (add_le_add heavy (add_le_add irregular_le le_rfl)).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : (0.999 : ℝ) ^ 1024 ≤ 3 / 8 := by norm_num
  have b : (0.999 : ℝ) ^ 2 ^ 17 ≤ (3 / 8) ^ 128 := by
    rw [show 2 ^ 17 = 1024 * 128 by norm_num, pow_mul]; exact pow_le_pow_left₀ (by positivity) a 128
  generalize (0.999 : ℝ) ^ 2 ^ 17 = y at b ⊢
  have : (1 : ℝ) / 2 ^ 205 + (1 / 2 ^ 205 + ((3 / 8) ^ 128 + ((2 ^ 17 : ℕ) : ℝ) * (1 / 2 ^ 189))) ≤ 1 / 2 ^ 171 := by norm_num
  linarith
end Block.Controls
