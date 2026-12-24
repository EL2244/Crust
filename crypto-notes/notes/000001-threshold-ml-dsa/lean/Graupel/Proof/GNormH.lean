import Graupel.Proof.GNormC
import Graupel.Proof.GNormPieces

open MeasureTheory Finset

namespace Mldsa.LawG.At120

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem normOK (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {U : Matrix ι ι ℝ}
    (c : Ctx (L.d ρ) U) (hR : SpecRem ι) : Ad.NormOK (L.F ρ U) (L.d ρ) U ncU :=
  normOK_of L h0 h1 c hR ncU rfl (fun π => le_rfl) rfl (fun k _ => le_rfl) le_rfl

end Mldsa.LawG.At120
