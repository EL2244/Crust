import TCB.Routine
/-! # A routine as a function on words -/
namespace PQ
open Isa Isa.Core Isa.X86

/-- For inputs that satisfy `P`, the routine at `name` terminates, accesses only its memory, runs in constant time and gives results
that satisfy `R`. -/
def Routine (p : Program) (name : String) (g : Sig) (P : List W → Prop) (R : List W → List W → Prop) : Prop :=
  ∃ entry f, p.labels.lookup name = some entry ∧
    (∀ x, P (g.words x) → R (g.words x) (f x)) ∧
    ∀ env, Loaded env p → Valid env p (g.contract p.data.length entry) f fun x => P (g.words x)

end PQ
