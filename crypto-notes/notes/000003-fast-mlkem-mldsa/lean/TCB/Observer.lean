import Isa.Include
/-! # What the observer of timing is shown -/
namespace PQ
open Isa.Core

/-- The rules of the processor model under which all assembly is read: the standard ones, and the source of `fmov`. -/
def observer : Observer := .fmov :: Observer.standard

/-- Every instruction shows what these rules name, without the exemption for public data, and has its meaning from the model. -/
def Watched (p : Program) : Prop := ∀ i ∈ p.code, i.sees = observer ∧ i.forPublic = false ∧ ∀ μ, i.mn ≠ .micro μ

end PQ
