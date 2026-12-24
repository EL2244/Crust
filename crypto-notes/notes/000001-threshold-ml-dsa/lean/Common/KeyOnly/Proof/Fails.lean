import Common.KeyOnly.Statement.Recovery
import Common.Ladder.Witness.Answers
/-! # The stock signer's rate of failure -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Common.KeyOnly
open Classical Regularity LowBits Ladder
open scoped ENNReal
theorem fail_key (m : Bytes) {L : ℕ} (hi : L ≤ 2 ^ 64) (a : Rho × Mat) {k : Pair} (hk : ShortKey k)
    (light : LowBits.Light (low (image a.2 k))) (hA : fine a.2 ≤ 1 / 2 ^ 190) :
    win World.rom.env.answer (do (← Stock.sign World.rom.hash 55 L a k m).elim (pure True) fun σ => do
      pure (sampleInBall (← World.rom.hash σ.ct) = 0)) (fun _ => none) ≤ .ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189) := by
  have few : Few settlesRom (fun _ => none) 0 := ⟨∅, le_rfl, fun x o h => by cases h⟩
  rw [Stock.sign, bind_assoc]
  refine (win_bind _ _ _ _).trans_le (LowBits.mean_le fun r hr => ?_)
  have few' := adds_digest lazyRom _ m _ 0 few r hr
  rw [win_bind]
  refine le_trans (LowBits.mean_mono fun r' => ?_) (loop_fails lazyRom ballMoment ballZero
    (fixedChallenge Main.pieces Main.envY Main.envF) hk light hA r.1 L few' (by omega))
  obtain ⟨x, s'⟩ := r'
  cases x with
  | none => exact win_le_one _ _ _
  | some σ => exact (win_bind _ _ _ _).trans_le (LowBits.mean_mono fun _ => (win_pure ..).le)
theorem fail_le (pre : Bytes) (L : ℕ) (hi : L ≤ 2 ^ 64) :
    LowBits.fail .rom pre Stock.key L ≤ 0.999 ^ L + L / 2 ^ 189 + 1 / 2 ^ 204 := by
  have heavy : mean (unif Mat) (fun A => mean Stock.key fun k => oneIf (¬ LowBits.Light (low (image A k)))) ≤
      .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal mostKeysLight)
    rw [← mean_oneIf, LowBits.mean_bind]
    exact congrArg _ (funext fun A => (LowBits.mean_map Stock.key (fun s => low (image A s)) fun t => oneIf (¬ LowBits.Light t)).symm)
  have each (a : Rho × Mat) : win World.rom.env.answer (do
      let s ← sample Stock.key; let m ← sample (message pre)
      (← Stock.sign World.rom.hash 55 L a s m).elim (pure True) fun σ => do
        pure (sampleInBall (← World.rom.hash σ.ct) = 0)) (fun _ => none) ≤
      mean Stock.key (fun k => oneIf (¬ LowBits.Light (low (image a.2 k)))) + (oneIf (¬ fine a.2 ≤ 1 / 2 ^ 190) +
        (.ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189))) := by
    rw [← LowBits.mean_const Stock.key (oneIf _ + _), ← LowBits.mean_add]
    refine (win_sample_bind _ _ _ _).trans_le (mean_mono_on fun k hk => ?_)
    by_cases light : LowBits.Light (low (image a.2 k)); swap
    · exact (win_le_one _ _ _).trans (le_trans (if_pos light).ge le_self_add)
    by_cases hA : fine a.2 ≤ 1 / 2 ^ 190; swap
    · exact (win_le_one _ _ _).trans (le_trans (if_pos hA).ge (le_self_add.trans le_add_self))
    exact ((win_sample_bind _ _ _ _).trans_le (LowBits.mean_le fun m _ => fail_key m hi a (short_key k hk) light hA)).trans
      (le_add_self.trans le_add_self)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [law_true]
  refine le_trans (le_of_eq (LowBits.mean_pure (fun _ => none) (win World.rom.env.answer _))) ?_
  refine (win_sample_bind _ _ _ _).trans_le ((LowBits.mean_mono each).trans ?_)
  rw [LowBits.mean_add, LowBits.mean_add, LowBits.mean_const, Common.mean_unif_prod, Common.mean_unif_prod]
  dsimp only
  rw [LowBits.mean_const, LowBits.mean_const]
  refine (add_le_add heavy (add_le_add irregular_le le_rfl)).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show (2 : ℝ) ^ 205 = 2 * 2 ^ 204 by norm_num]; ring
theorem fails : Fails := by
  refine ⟨fail_le, fun pre => (fail_le pre _ (by norm_num)).trans ?_⟩
  have a : (0.999 : ℝ) ^ 1024 ≤ 3 / 8 := by norm_num
  have b : (0.999 : ℝ) ^ 2 ^ 17 ≤ (3 / 8) ^ 128 := by
    rw [show 2 ^ 17 = 1024 * 128 by norm_num, pow_mul]; exact pow_le_pow_left₀ (by positivity) a 128
  refine (add_le_add_left (add_le_add_left b _) _).trans ?_
  norm_num
end Common.KeyOnly
