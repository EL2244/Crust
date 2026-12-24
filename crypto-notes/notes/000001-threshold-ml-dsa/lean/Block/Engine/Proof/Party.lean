import Block.Engine.Statement.Party
open Common Common.Coin
noncomputable section
namespace MoulinBlock.Engine
open Classical Finset
variable {G : Setup} {β : Type}

variable (D : Scene G)

theorem padOf_zero : padOf 0 = 0 := by
  simp [padOf, poly]

variable (j : Party G)
end MoulinBlock.Engine
