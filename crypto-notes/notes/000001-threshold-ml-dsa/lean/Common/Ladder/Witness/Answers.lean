import Common.LowBits.Proof.Fresh
import Common.LowBits.Proof.Keys
import Common.LowBits.Proof.Signs
import Common.LowBits.Proof.BallMoment
import Common.Ladder.Proof.Law
/-! # The signing oracle of the games answers -/
set_option exponentiation.threshold 600
noncomputable section
namespace Common.Ladder.Witness
open Classical Regularity LowBits
open scoped ENNReal

/-- In the random oracle model, the stock signer gives up on a message with a probability that falls with the number of
passes. The rate `0.999` is loose: about one attempt in five is accepted. -/
def SignerAnswers : Prop := ∀ (m : Bytes) (L : ℕ), L ≤ 2 ^ 64 →
  World.rom.Pr (do
    let a ← World.rom.matrix; let s ← sample Stock.key
    pure ((← Stock.sign World.rom.hash 55 L a s m) = none)) ≤ 0.999 ^ L + 1 / 2 ^ 124

theorem one_key (m : Bytes) {L : ℕ} (hi : L ≤ 2 ^ 64) (a : Rho × Mat) {k : Pair} (hk : ShortKey k)
    (light : Light (low (image a.2 k))) (hA : fine a.2 ≤ 1 / 2 ^ 190) :
    win World.rom.env.answer (do pure ((← Stock.sign World.rom.hash 55 L a k m) = none)) (fun _ => none) ≤
      .ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189) := by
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
  | some σ => rw [win_pure, if_neg (by simp)]; exact zero_le
theorem signerAnswers : SignerAnswers := fun m L hi => by
  have heavy : mean (unif Mat) (fun A => mean Stock.key fun k => oneIf (¬ Light (low (image A k)))) ≤
      .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal mostKeysLight)
    rw [← mean_oneIf, LowBits.mean_bind]
    exact congrArg _ (funext fun A => (LowBits.mean_map Stock.key (fun s => low (image A s)) fun t => oneIf (¬ Light t)).symm)
  have each (a : Rho × Mat) : win World.rom.env.answer (do
      let s ← sample Stock.key; pure ((← Stock.sign World.rom.hash 55 L a s m) = none)) (fun _ => none) ≤
      mean Stock.key (fun k => oneIf (¬ Light (low (image a.2 k)))) + (oneIf (¬ fine a.2 ≤ 1 / 2 ^ 190) +
        (.ofReal 0.999 ^ L + L * .ofReal (1 / 2 ^ 189))) := by
    rw [← LowBits.mean_const Stock.key (oneIf _ + _), ← LowBits.mean_add]
    refine (win_sample_bind _ _ _ _).trans_le (mean_mono_on fun k hk => ?_)
    by_cases light : Light (low (image a.2 k)); swap
    · exact (win_le_one _ _ _).trans (le_trans (if_pos light).ge le_self_add)
    by_cases hA : fine a.2 ≤ 1 / 2 ^ 190; swap
    · exact (win_le_one _ _ _).trans (le_trans (if_pos hA).ge (le_self_add.trans le_add_self))
    exact (one_key m hi a (short_key k hk) light hA).trans (le_add_self.trans le_add_self)
  have hL : (L : ℝ) * (1 / 2 ^ 189) ≤ 2 ^ 64 * (1 / 2 ^ 189) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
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
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 / 2 ^ 205 + 1 / 2 ^ 205 + 2 ^ 64 * (1 / 2 ^ 189) : ℝ) ≤ 1 / 2 ^ 124 := by norm_num
  linarith
end Common.Ladder.Witness
