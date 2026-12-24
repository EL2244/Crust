import Graupel.Proof.GLawGLAsm
import Graupel.Proof.GLawGLIdeal
import Graupel.Proof.GLawGLInter
import Graupel.Proof.GLawGLPot
import Graupel.Proof.GLawGLPrim
import Graupel.Proof.GLawGLX
import Graupel.Proof.GLawGLXi
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (StepC NormC NormOK)

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V Λ : Type} [Fintype Λ] {Y : Layout ι J}

theorem specBlock : SpecBlock Ξ ι J V Λ :=
  specBlock_of (specPot Ξ ι J V Λ) (specLin ι J _) (specPrim ι J _) (specXi ι J _)
    (specX (specPot Ξ ι J V Λ) (specLin ι J _) (specPrim ι J _) (specIdeal Ξ ι J _))

theorem theoremG' [Countable V] (S : Source Ξ ι) {ρ cap gb η1 m0 v0 s0 σ eps : ℝ} {d : ℕ → ℝ}
    {U : Matrix ι ι ℝ} {A : Tests Y V Λ Ξ} {W : J → V × Λ → (ι → ℝ) → ℝ} {e e' : J → V × Λ → Ξ → ℝ}
    {c : StepC} {P : Type} [Fintype P] {nc : NormC P} {n a2 : ℕ} (hU : Flat U)
    (hn : Fintype.card J ≤ n) (hD : Dom S ρ cap gb η1 m0 v0 A W e e' c)
    (hN : NormOK (S.F ρ) d U nc) (hC : Close n (Fintype.card ι) a2 gb η1 m0 v0 c nc s0 σ eps)
    (hs : 1 ≤ s0) (hσ : 1 ≤ σ) (he : 0 ≤ eps) : Concl S ρ A (a2 + 2) s0 σ eps :=
  specInter Y S ρ A (a2 + 2) s0 σ eps (by have := hD.fam.ρ_pos; have := hD.fam.ρ_lt; nlinarith)
    (fun j b l => hD.fam.g_pos j (b, l)) (fun j b l => hD.fam.g_lt j (b, l)) hD.P0_pos hD.P0_sum
    hD.pa_nonneg hD.pr_nonneg hD.total (by omega) hs hσ he
    (specBlock Y S ρ cap gb η1 m0 v0 s0 σ eps d U A W e e' c P nc n a2 hU hn hD hN hC)

end Mldsa.LawG.Lb
