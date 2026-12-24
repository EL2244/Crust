import Sylvanite.Spec.Lemmas.Math.Sample.Bound
import Sylvanite.Spec.Math.Sample.Total
import Sylvanite.Gen.T.Params
/-! The Boolean check `samplersOk` that the sampler calls of a suite meet the side conditions of the sampler theorems. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Sample
open Sylvanite.Sample Sylvanite.Spec.Sample

/-- The steps in use. -/
def steps (l : params.Ladder) : Ladder := (l.steps.val.take l.len.val).map fun z => (z.1.val, z.2.val)

/-- The calls of SPEC.md's Blind and KeyGen are covered by the sampler theorems. The guard mask
uses at most 4096 base samples, so its pool overflows with probability at most 2^-216. -/
def samplersOk (S : params.Suite) : Bool :=
  gaussOk (steps S.lad_r) (S.n.val * S.deg.val) && gaussOk (steps S.lad_w) (S.m.val * S.deg.val) &&
  gaussOk (steps S.lad_y1) S.j1.val && gaussOk (steps S.lad_y2) S.j2.val &&
  cosetOk (steps S.lad_beta) S.kappa_beta.val (S.m.val * S.deg.val) &&
  gaussOk (steps S.pk.lad_g) S.pk.jg.val &&
  decide (gaussUnits (steps S.pk.lad_g) S.pk.jg.val ≤ 4096) &&
  [S.lad_r, S.lad_w, S.lad_y1, S.lad_y2, S.lad_beta, S.pk.lad_g].all (·.len.val ≤ 20)

end Sylvanite.Impl.Sample
