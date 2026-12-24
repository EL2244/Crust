import SelfTarget.OneOracle
/-! Terms for bounds in which SelfTargetMSIS with one oracle takes the place of the form with two oracles. -/
namespace Threshold.Target
open Skel Skel.Q Quant
open E2E (Y Mat Sb Sol)

/-- T and U turn solvers of the form with two oracles into solvers of SelfTargetMSIS with one oracle. -/
abbrev Turn := (Sb → Mat → List Fields.Fq → Prog Bytes Y Sol) → Wide → Prog Pt Ball ((Nat → Int) × Octets)
end Threshold.Target
