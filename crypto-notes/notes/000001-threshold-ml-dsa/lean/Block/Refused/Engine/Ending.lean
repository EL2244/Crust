import Block.Engine.Statement
/-! # The protocol that follows the engine, with another last step -/
noncomputable section
open Common MoulinBlock.Engine.Shared
namespace MoulinBlock.Engine
variable {G : Setup} {α : Type} {K : Rest G α} (lay : Task G → Layout G) (l : α → K.σ → Prog K.Z K.V Bool)
variable (K) in
/-- Rest.after, where l judges the run. All moves and answers stay. -/
@[reducible] def Rest.afterWith : After K.face α := { K.after lay with last a w := l a w.1 }
/-- Draw.after, where l judges the run. -/
@[reducible] def Draw.afterWith (D : Draw K) : After K.face α := { D.after lay with last a w := l a w.1 }
end MoulinBlock.Engine
