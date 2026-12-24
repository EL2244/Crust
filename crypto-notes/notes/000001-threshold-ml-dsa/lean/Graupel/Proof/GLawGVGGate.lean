import Graupel.Proof.GLawGVGClip
import Graupel.Proof.GLawGVGLabel
import Graupel.Proof.GLawGVGWin2

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.VG

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type}

theorem gateOfNum : GateOfNum Ξ ι J V := by
  intro Y P q K Z dS U S ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res C hN hA
  exact
    { v_le := vg_v_le hN
      P0_pos := vg_P0_pos hN hA
      P0_sum := vg_P0_sum hN
      g_pos := vg_g_pos hN hA
      g_le := vg_g_le hN hA
      c_le := vg_c_le hN hA
      pa_nonneg := vg_pa_nonneg hN hA
      pr_nonneg := vg_pr_nonneg hN hA
      total := vg_total hN
      window := vg_window hN hA
      above_le := vg_above_le hN hA
      above_ge := above_ge_of hN hA
      zt_meas := vg_zt_meas P Z dS ρ nat eps U.v U.r
      zt_dep := vg_zt_dep P Z dS ρ nat eps U
      zt_le := zt_le_of hN hA
      zt_sum := zt_sum_of hN hA
      zt_res := zt_res_of hN hA
      label := label_of hN hA }

end Mldsa.LawG.VG
