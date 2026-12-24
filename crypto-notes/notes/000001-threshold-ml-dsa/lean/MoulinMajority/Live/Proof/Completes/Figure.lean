import MoulinMajority.Live.Proof.Keygen.Top
import MoulinMajority.Live.Proof.Void.Top
/-! # Liveness of majority Moulin: the network completes its batches, with figures -/
noncomputable section
namespace MoulinMajority.Live
open Classical Finset Shared.Games Moulin.Proof

/-- With 2,048 runs of key generation, Done fails with at most this chance. -/
def CompletesFigure : Prop := ∀ (G : Setup) ρ tries (search : Search G) m late n, G.Ok → Room G ρ 2048 n → Choice G ρ late → (G.members ρ).Nonempty →
  (game fun o _ => pure (decide ¬ Done ρ m n o)).chance (network (oneSession ρ 2048 tries search m late) n) ≤
    2 * checkError G + blameError G + (2 + samplerFactor G) / 2 ^ 90 + n / 2 ^ 31 + (n + 1) / 2 ^ (22.88 : ℝ)
/-- With 2,048 runs of key generation and room under the caps, the network completes a session in each of its n batches
but for the errors of the check, (2 + the samplers' factor) 2^-90, n 2^-31 and (n + 1) 2^-22.88. -/
theorem completes_figure : CompletesFigure := fun G ρ tries search m late n hG room choice ne => by
  have := completes G ρ 2048 tries search m late n _ _ hG room choice (keygen_figure G (oneSession ρ 2048 tries search m late) n hG room ne rfl)
    (void_rare G (oneSession ρ 2048 tries search m late) n hG)
  linarith
end MoulinMajority.Live
