import Refine.MoulinHelped.Proof.Decode.Arith
open Common Moulin MoulinHelped
/-! # The points of a misfit, and the arithmetic of both fields -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset
variable {G : Setup}

/-- The points that a misfit reads as it stands: value k is column k, and 0 past the last. -/
def pointsOf (m : decode.Misfit) : Party G → MoulinMajority.Vals := fun i k => m.values.val[k]?.elim 0 (pointAt m.parties.val · (G.point i))
/-- The two scalar types compute mod P and mod q on values below the modulus. -/
structure Fields where
  P : Arith field.Fp.Insts.Moulin_coreFieldScalar Fp
  Q : Arith field.Fq.Insts.Moulin_coreFieldScalar Fq
  valP : ∀ a, P.val a = (a.val : Fp)
  valQ : ∀ a, Q.val a = (a.val : Fq)
  goodP : ∀ a, P.good a ↔ a.val < Moulin.P
  goodQ : ∀ a, Q.good a ↔ a.val < q
end Refine.Helped.Plan
