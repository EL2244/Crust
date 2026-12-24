import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Spec.Lemmas.Math.Projection.Certs
import Sylvanite.Spec.Lemmas.Math.PkCert.Suites
import Sylvanite.Spec.Math.Nizk.NumCheck
/-! The checks of constants refuse values that are slightly wrong. -/
namespace Sylvanite.Witness.Controls

open Math.Projection in
/-- A value of `μ` below `(1 + exp (-t)) / 2`, a gap in the cells, a threshold just above the certified one. -/
theorem projection : ({ cert_c3_t246 with μ := 54270 } : Cert).check = false ∧
    ({ cert_c3_t246 with pts := cert_c3_t246.pts.drop 1 } : Cert).check = false ∧
    xcheck 320 num(level) (246 / 100) (2257 / 100) (5428 / 10000) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

open Math.PkCert Math.PkCert.Suites in
/-- A bound on `σ₁²` that is one too small. -/
theorem cert : ({ p192t with σ₁sq := p192t.σ₁sq - 1 } : KeyCert).ok 256 num(q_P192T) 256 = false := by
  decide +kernel

/-- One query fewer than in `numA_P192T`. -/
theorem queries : ¬ Nizk.NumCore num(q_P192T) num(qb_P192T) 14 num(psi_P192T) num(k_P192T) num(rows_P192T)
    num(ell_P192T - 1) num(eta_P192T) 15 num(thr_P192T) num(level) :=
  fun h => absurd h.query (by decide +kernel)

end Sylvanite.Witness.Controls
