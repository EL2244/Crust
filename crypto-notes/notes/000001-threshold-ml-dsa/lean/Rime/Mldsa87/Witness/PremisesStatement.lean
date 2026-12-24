import Rime.Mldsa87.Statement.Closed
import Rime.Mldsa87.Statement.IdentityClaims
import Rime.Mldsa87.Witness.FlagsStatement
/-! # Rime at ML-DSA-87: the premises of the bounds with numbers can be met

At 22 of the 48 rows (all rows with stock pieces, and 2 of 2 and 2 of 3 with Gaussian pieces), and for each corrupt
set of fewer than T parties, a world with toy primitives meets the caps and the premise on the identity signer at δ =
0, together with the hypotheses of the bounds and an adversary that wins with a probability above 0. It wins by luck
on the oracles. The witnesses show no rate, no right side under 1 and nothing on the real primitives. At the other 26
rows, all with Gaussian pieces, no run of the game is shown. Premised of Rime.Mldsa87.Statement.Numbers meets the
premises there. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
open Rime.Mldsa87.MaskedForm.Witness (counts)
/-- The caps of the bound in numbers, an identity signer that never gives up, and a signature for a forger that has none. -/
def Premised {ρ : Row} (W : World ρ.n) : Prop := Closed.Capped W ∧ Rarely W.identity 0 ∧ Nonempty W.identity.Sig
/-- A world meets Premised, and an adversary within the hypotheses of the bounds wins the masked game with a probability
above 0. The claim asks for no honest step before the win, and an adversary with no oracle call meets the caps, so it
shows that the premises agree and no more. -/
def Met : Prop := Witness.InToyWorlds fun ρ W Φ x => Premised W ∧ ∀ least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
  Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
  0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow
/-- The same in the game with accept bits first. -/
def FlagsMet : Prop := Witness.Flags.Each fun ρ W Φ x => Premised W ∧ ∀ least weak, ∃ (F : Flags.Foe Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
  Sends Sum.isLeft F.shadow N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
  0 < Flags.chance x Φ (counts ρ) least weak F.shadow ∧ 0 < Flags.printed x Φ (counts ρ) least weak F.shadow
end Rime.Mldsa87.MaskedForm.Model.Identity
