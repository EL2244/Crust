import Moulin.Model.Nonce
import Moulin.Proof.Nonce.Close2
import Moulin.Proof.Nonce.NormH
import Moulin.Proof.Nonce.Rem
import Moulin.Proof.Renyi.Ad

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Act : Type}
  {Y : Layout ι J}

theorem theoremG_k21_of [Countable Act] (hDB : DBH (law.d rho)) (hH : Fintype.card ι = 11264)
    {U : Matrix ι ι ℝ} (hU : Flat U) (hJ : Fintype.card J ≤ 4) {A : Acts Y Act}
    {bb Smax cap ρ0 : ℝ} (h0 : 0 ≤ ρ0) (h1 : ρ0 ≤ 1 / 2 ^ 41)
    (hG : Gate rho bb Smax cap (369 / 500) (99 / 100) ρ0 A) {c : StepC} (hc : C2.StepB c)
    (hS : StepOK rho Smax cap (369 / 500) ρ0 A c) :
    ConclM (srcG law rho U) rho A 512 (C2.Cl.s0q : ℝ) (C2.Cl.sigq : ℝ) (C2.Cl.epsq : ℝ) := by
  have hρ : 0 < rho := Real.sqrt_pos.2 (by norm_num)
  have hC := C2.close2 (gb := 369 / 500) (cb := 99 / 100) (ρ0 := ρ0) (c := c) (by norm_num)
    (by norm_num [C2.Cl.gbq]) (by norm_num) (by norm_num [C2.Cl.cbq]) h0
    (by simpa [C2.Cl.r0q] using h1) hc
  rw [← hH] at hC
  exact theoremG (srcG law rho U) hρ rho_lt hU h0 hJ hG hS
    (normOK_src law hρ.le rho_lt ⟨hH, hU, hDB⟩ specRem) hC
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ C2.Cl.s0q))
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ C2.Cl.sigq))
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ C2.Cl.epsq))

end Moulin.Proof.Nonce
