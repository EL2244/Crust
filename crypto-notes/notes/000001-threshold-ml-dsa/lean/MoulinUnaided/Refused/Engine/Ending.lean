import MoulinUnaided.Statement.EngineDrawn
/-! # The protocol that follows the engine, with another last step -/
noncomputable section
namespace MoulinUnaided.Engine
open Common Moulin Moulin.Engine
variable {G : Setup} {α : Type} {K : Rest G α} (lay : Moulin.Engine.Task G → Layout G) (l : α → K.σ → Prog K.Z K.V Bool)
variable (K) in
/-- Rest.after, where l judges the run. All moves and answers stay. -/
@[reducible] def Rest.afterWith : After K.face α := { K.after lay with last a w := l a w.1 }
/-- Draw.after, where l judges the run. -/
@[reducible] def Draw.afterWith (D : Draw K) : After K.face α := { D.after lay with last a w := l a w.1 }
end MoulinUnaided.Engine
