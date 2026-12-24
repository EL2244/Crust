import MoulinUnaided.Layout.Placing
/-! # The layouts meet the engine's conditions -/
namespace MoulinUnaided.Layout
open Moulin.Engine

/-- For each task and each parameter row, the layout of the specification meets all that the engine's theorem asks of a layout. -/
def LayoutsFit : Prop := ∀ (G : Moulin.Engine.Setup) (t : Task G) r, t.Ok → ((placing (kindOf t)).layout (kindOf t) r t.to).Fits t
end MoulinUnaided.Layout
