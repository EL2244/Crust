import Refine.PingoHelped.Proof.Ahead.Steps
import Refine.PingoHelped.Proof.Ahead.Brief
import Refine.PingoHelped.Proof.Ahead.Desk
import Refine.PingoHelped.Proof.Ahead.DeskKeeps
import Refine.PingoHelped.Proof.Ahead.Rules
import Refine.PingoHelped.Proof.Ahead.Turns
/-! # Pingo with helpers ahead in Rust

The module ahead of the crate glaze-helped is translated to Lean by Charon and Aeneas (Rust.PingoHelpedAhead). The claims say that it computes
a Lean text of sections 4 to 7 of specs/glaze-helped-ahead.md (Statement.AheadValues, AheadSteps and AheadDesk). Pieces, points, weights
and the claim of the relation are those of the model Pingo. Halvings, pads, deposits and the engine for the powers are written anew
and joined to no model (Pingo.Powers has a game on this engine alone). No game of signing has this form, and no claim bounds an
adversary, says that pads cancel or that honest runs pass.

**Outside.** The five rows for this form alone, the builds with the features dealer and lab, and the calls stored, names, order, content and
view. Two calls of the rotation that read floats enter as premises, and so does Prompt, and none of the three is shown. black_box and
ct::open are read as the identity, Drop as no step, memory::Wiped of pingo as Box and wiped! as its body, and the allocator never refuses (one reply to Echo may pass 2^32
bytes). Calls run one at a time, so (D8) is one act, and the text applies it to the state that Prove leaves. The claims also hold on copied
pools and on repeated fresh bytes, places stand in any order, and no law of a coin, draw or string is shown. -/
namespace Refine.PingoHelped.Ahead
theorem fields : Binary ∧ Foldings ∧ Halves := ⟨binaryField, foldings, halves⟩
theorem deposits : Values ∧ Powered := ⟨heldValues, powered⟩
theorem session : Refines ∧ OwnBrief := ⟨refines, ownBrief⟩
theorem rules : Once ∧ InTurn ∧ Next ∧ Spends ∧ Stays := ⟨once, inTurn, next, spends, stays⟩
theorem desk : Coordinates ∧ KeepsMu ∧ OwnPicks := ⟨coordinates, keepsMu, ownPicks⟩
end Refine.PingoHelped.Ahead
