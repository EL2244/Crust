import ExactSeeds.Statement.Further
import ExactSeeds.Proof.One
import ExactSeeds.Proof.Detach
import ExactSeeds.Proof.GameFresh
import ExactSeeds.Proof.GameTop
import ExactSeeds.Proof.GameTheta
import ExactSeeds.Proof.Guess
import Common.LowBits.Main
/-! # The online theorems against the stock game that shows `t₁` alone -/
noncomputable section
namespace ExactSeeds.Proof
open Common Online

theorem standardKey_of (h : Unforgeable) (h' : StrongUnforgeable) : Further.StandardKey := by
  intro H e S N L M B pre solver hs hd W C step
  have t := pow_nonneg (zero_le_one.trans (Terms.one_le_theta S hd)) N
  obtain ⟨a, b⟩ := LowBits.Main.forTypicalKeys H e Stock.key (L + 1) pre solver M (toStock W S L B) LowBits.short_key
  exact ⟨(h H e S N L B hs hd).trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left a _) _) t),
    (h' H e S N L B hs hd).trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left b _) _) t)⟩

/-- **With the standard's public key.** -/
theorem standardKey : Further.StandardKey :=
  standardKey_of (unforgeable_of detach (fresh_of oneMessage)) (strongUnforgeable_of detach (fresh_of oneMessage) guessAmong)
end ExactSeeds.Proof
