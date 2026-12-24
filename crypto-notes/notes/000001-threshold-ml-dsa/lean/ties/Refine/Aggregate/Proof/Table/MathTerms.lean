import Refine.Aggregate.Statement.Terms

namespace Refine.Aggregate.Terms

open Aggregate.Iop

def pt {E : Type} [Zero E] (l : List E) : ℕ → E := fun k => l.getD k 0

variable {E : Type} [Field E]

def TermList.Stacked (L : TermList E) : Prop := L.Formed ∧ L.types.length = 2 ^ L.lty

end Refine.Aggregate.Terms
