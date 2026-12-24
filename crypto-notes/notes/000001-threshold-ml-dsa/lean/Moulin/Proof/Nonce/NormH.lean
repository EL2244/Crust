import Moulin.Proof.Nonce.Norm
import Moulin.Proof.Nonce.NormC

open MeasureTheory Finset

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem normOK (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {U : Matrix ι ι ℝ}
    (c : Ctx (L.d ρ) U) (hR : SpecRem ι) : Ad.NormOK (L.F ρ U) (L.d ρ) U ncK :=
  normOK_of L h0 h1 c hR ncK rfl (fun π => le_rfl) rfl (fun k _ => le_rfl) le_rfl

theorem normOK_src (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {U : Matrix ι ι ℝ}
    (c : Ctx (L.d ρ) U) (hR : SpecRem ι) : Ad.NormOK ((Ad.srcG L ρ U).F ρ) (L.d ρ) U ncK := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  rw [Ad.srcG_F L hρ2 c.flat.orth]
  exact normOK L h0 h1 c hR

end Moulin.Proof.Nonce
