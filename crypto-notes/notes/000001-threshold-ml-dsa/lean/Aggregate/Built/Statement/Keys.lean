import Aggregate.Inner.Statement.Relation
import Aggregate.Statement.Module

/-! # Keys and matrices, as the registered rows read them -/

noncomputable section
namespace Aggregate.Built
open Classical Aggregate.Iop
open Common (Bytes)
open Fips204 (real expandA ml65)

/-- A matrix by the residues of its coefficients. -/
def residues (G : Digest.KeyMatrix) : Mod.Mat Mod.pinned :=
  (fun t c u => .ofNat _ (G (.inl t) c u).val, fun r c u => .ofNat _ (G (.inr r) c u).val)

/-- ExpandA, run to its end. The bound on its loops is any one at which it ends, since a larger bound gives the same matrix. -/
def expand (rho : Bytes) (k : Fin 6) (m : Fin 5) (i : Fin 256) : ZMod 8380417 :=
  if h : ∃ b, (expandA ml65 real b rho).isSome then ((expandA ml65 real h.choose rho).get h.choose_spec)[k][m][i] else 0

end Aggregate.Built
