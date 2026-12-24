import Block.Joined.Layout.Rule
import Block.Engine.Statement.Layouts
/-! # The layouts meet the engine's conditions, and have the lists and counts of the specification -/
namespace Block.Joined.Layout
open MoulinBlock.Engine

/-- **For each task and each parameter row, the layout meets all that the engine's theorem asks of a layout.** -/
def LayoutsFit : Prop := ∀ (G : Setup) (t : Task G) r, t.Ok → ((placing (kindOf t)).layout (kindOf t) r t.to).Fits t
/-- **The layouts have the lists of the specification**: 652 ciphertexts and the 725 pairs `blockPairs` in a block, and the lists of
shorter sessions in key generation and resharing. A block alone takes the constants of a block. -/
def ListsAgree : Prop := ∀ (G : Setup) (t : Task G) r, let L : Layout G := (placing (kindOf t)).layout (kindOf t) r t.to
  L.Lists t ∧ L.block = t.isBlock
/-- **The counts of Table 2 of specs/moulin-block.md.** Round 3 opens 5,805,993 squares. Round 4 opens 135,168 ties to copies and
1,340,800 to the masks of lines, and round 5 opens 670,208 to the masks of coordinates. If no attempt is void, the rounds from 4 on
open 4,122,351 values. -/
def Counts : Prop := {s : Sign | s.Uses .block}.ncard = 5805993 ∧ ∀ V : View, V.k = .block →
  let ties (n : ℕ) (p : Mask → Bool) := {m | p m ∧ V.Shows (.tie m) ∧ m.round .block = n}.ncard
  ties 4 (· matches .copy ..) = 135168 ∧ ties 4 (· matches .left _ | .right _) = 1340800 ∧ ties 5 (· matches .sg _) = 670208 ∧
    ((∀ i, (V.taken i).isSome) → {x | V.Shows x}.ncard = 4122351)
end Block.Joined.Layout
