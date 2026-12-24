import Ml87.Glaze.Game.Statement.Closed
import Ml87.Glaze.Game.Statement.HonestWhole
/-! # Glaze: each size of a key signs

The bounds on forgery also hold for a dealer that serves no size. In the setting of `Statement/Closed` the served sizes are those of `FamilySizes`, and each of them signs
under the public key of each good matrix and deal. The claim reads the deal through this public key alone, so two sizes may sign under different deals with the same public key.
The proof follows one path on a constant hash, which the shares of another key pass too (`Witness/OtherKey`). No rate is shown here. `BlockFigure` and `HintFigure` speak of a set whose row asks for no longer blocks than the key has. With the shorter blocks of the other size,
`Row.gain` is 0.28 for 17 signers and 0.39 for 13 (computed), against 0.65. No control shows that the rules
which tie a pool to the row of its size are needed. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest
open Finset hiding image

/-- **Under one public key, each listed set of a served size signs** each message with a positive chance, over ideal coins and with the printed argument, from one pool of one block.
This holds under the public key of each matrix with even cosets and each deal that the dealer can hand out. -/
def EachSizeSigns : Prop := ∀ ρ ∈ rows, ∀ (L : Finset (Party ρ) → Prop) (a : Rho × Mat), Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 →
  ∀ d ∈ (given (deal ρ) (ρ.familyDealer L).pass).support, ∀ (S : Finset (Party ρ)) id M, (ρ.family #S).T' = #S → L S → ∀ last ∈ S,
    0 < (⟨S, id, 1, M⟩ : Job (ρ.written L)).signs₃ ρ.K 1 #S ∅ last (· = (a, image a.2 d.secret))

end Glaze.Game
