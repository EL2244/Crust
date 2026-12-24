import ExactSeeds.Robust.Proof.KeysCalls
import ExactSeeds.Robust.Proof.KeysReduce
import ExactSeeds.Proof.Whole
import ExactSeeds.Proof.GameTop
import ExactSeeds.Proof.GameFresh
import ExactSeeds.Proof.Detach
import ExactSeeds.Proof.One
import ExactSeeds.Proof.Guess
/-! # The bounds for the parties and for many keys, from the reduction to the online game and the bounds there -/
set_option exponentiation.threshold 600
namespace ExactSeeds.Robust.Proof
open Common Finset Fips204
open ExactSeeds.Proof (detach fresh_of oneMessage guessAmong asks whole_arith sizes_of designDelta meanWide meanKept)

theorem unforgeable_of (reduces : Reduces) : Unforgeable := fun H expandA Γ ρ C Q L B valid few small =>
  ⟨(reduces H expandA Γ ρ C Q false B valid few).trans (ExactSeeds.Proof.unforgeable_of detach (fresh_of oneMessage)
      H expandA Γ.setting Q L _ (bounded _ Γ ρ C Q B) small),
    (reduces H expandA Γ ρ C Q true B valid few).trans (ExactSeeds.Proof.strongUnforgeable_of detach (fresh_of oneMessage) guessAmong
      H expandA Γ.setting Q L _ (bounded _ Γ ρ C Q B) small)⟩
theorem keysUnforgeable_of (reduces : Reduces) : Keys.Unforgeable := fun H expandA Γ ρ C Q n L B valid few small runs =>
  have h := unforgeable_of reduces H expandA Γ ρ C Q L (Keys.guess _ Γ ρ C Q n B) valid few small
  ⟨(keysReduces H expandA Γ ρ C Q n false B runs).trans (mul_le_mul_of_nonneg_left h.1 (by positivity)),
    (keysReduces H expandA Γ ρ C Q n true B runs).trans (mul_le_mul_of_nonneg_left h.2 (by positivity)),
    asks _ Γ.setting L Q _ (bounded _ Γ ρ C Q _)⟩
theorem asWritten_of (reduces : Reduces) : Keys.AsWritten := fun X b Γ ρ C strong Q n L M B pre solver valid few small runs tries ball =>
  have h := ExactSeeds.Proof.asWritten X b Γ.setting strong Q L M _ pre solver (bounded _ Γ ρ C Q (Keys.guess _ Γ ρ C Q n B))
    small tries ball
  ⟨(keysReduces _ _ Γ ρ C Q n strong B runs).trans (mul_le_mul_of_nonneg_left
    ((reduces _ _ Γ ρ C Q strong _ valid few).trans h.1) (by positivity)), h.2⟩
theorem atDesign_of (reduces : Reduces) : Keys.AtDesign := by
  intro X Γ ρ C strong Q n B pre solver valid few slots f12 hQ runs W S B' F hard premises
  have e : Γ.setting = ⟨design, Γ.f, Γ.carry⟩ := by rw [Profile.setting, slots]
  have s := sizes_of designDelta meanWide meanKept Γ.f Q Γ.carry f12 hQ
  have d : Γ.σ.delta < 1 := by rw [slots]; exact s.1
  have h := (asWritten_of reduces X .least Γ ρ C strong Q n 813 (2 ^ 38) B pre solver valid few d runs rfl (by decide)).1
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  refine whole_arith ENNReal.toReal_nonneg (by positivity) (one_le_pow₀ (ExactSeeds.Proof.Terms.one_le_theta Γ.setting d))
    (by rw [e]; exact s.2.1) h ?_
  have r : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
  have r' : ((Q : ℝ) + (2 ^ 38 : ℕ)) ^ 2 / 2 ^ 256 ≤ (5.14 * 2 ^ 64 + 2 ^ 38) ^ 2 / 2 ^ 256 := div_le_div_of_nonneg_right r (by positivity)
  have v : (Q : ℝ) / 2 ^ 299 ≤ 5.14 * 2 ^ 64 / 2 ^ 299 := div_le_div_of_nonneg_right hQ (by positivity)
  have n : (5.14 * 2 ^ 64 + 2 ^ 38 : ℝ) ^ 2 / 2 ^ 256 + 1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512 + 5.14 * 2 ^ 64 / 2 ^ 299 ≤
      1 / 2 ^ 123 := by
    push_cast; norm_num
  linarith
end ExactSeeds.Robust.Proof
