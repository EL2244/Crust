import MoulinHelped.Live.Proof.Keygen.Top
import MoulinHelped.Live.Proof.Void.Top
/-! # Liveness of helped Moulin: the network completes its batches, with figures -/
open MoulinMajority MoulinMajority.Live
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof

/-- With 2,048 runs of key generation, Done fails with at most this chance. -/
def CompletesFigure : Prop := ∀ (G : Setup) ρ tries (search : Search G) m late fast n, G.Ok → Room G ρ 2048 n → Choice G ρ late → (G.members ρ).Nonempty →
  (game fun o _ => pure (decide ¬ Done ρ m n o)).chance (network (oneSession ρ 2048 tries search m late fast) n) ≤
    2 * checkError G + blameError G + (2 + samplerFactor G) / 2 ^ 90 + n / 2 ^ 31 + (n + 1) / 2 ^ (22.88 : ℝ)
/-- With 2,048 runs of key generation and room under the caps, the network completes a session in each of its n batches
but for the errors of the check, (2 + the samplers' factor) 2^-90, n 2^-31 and (n + 1) 2^-22.88. -/
theorem completes_figure : CompletesFigure := fun G ρ tries search m late fast n hG room choice ne => by
  have := completes G ρ 2048 tries search m late fast n _ _ hG room choice (keygen_figure G (oneSession ρ 2048 tries search m late fast) n hG room ne rfl)
    (void_rare G (oneSession ρ 2048 tries search m late fast) n hG)
  linarith
end MoulinHelped.Live
