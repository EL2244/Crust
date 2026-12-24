import Refine.PingoHelped.Statement.AheadCalls
import Refine.PingoHelped.Statement.Draws
/-! # Helpers ahead: the steps on the code's own engine, rotation, steering and draws -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Rust glaze_helped Refine.Pingo
open _root_.Pingo

/-- Under the premises of OwnCalls, the code's own calls meet both premises of Refines on calls outside. -/
def OwnBrief : Prop := ∀ [Ext] [Nonempty Scores.KeptWords], Proposes → Matrices → Prompt → Words64 →
  ∀ (Γ : Family) (key : key.Key) (K : Signer Γ) k A S, IsKey key K → Steered key.group.val k → Drawing key Γ.row A S →
  ∃ O live, Meets key O live ∧ Brief O live

end Refine.PingoHelped.Ahead
