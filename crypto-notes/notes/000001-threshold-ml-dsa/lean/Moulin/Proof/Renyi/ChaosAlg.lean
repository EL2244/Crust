import Moulin.Proof.Renyi.ChaosAlg3
import Moulin.Proof.Renyi.ChaosAlg4

namespace Moulin.Proof.Renyi

theorem alg {ι : Type} [Fintype ι] [DecidableEq ι] : Alg ι where
  symm := AlgP.symm
  add_left := AlgP.add_left
  smul_left := AlgP.smul_left
  sum_left := fun s f q => AlgP.sum_left s f q
  nonneg := AlgP.nonneg
  cs := AlgP.cs
  eq_sum := AlgP.eq_sum
  X_mul := AlgP.X_mul
  euler := AlgP.euler
  orth_deg := AlgP.orth_deg
  lin_lin := AlgP.lin_lin
  lin_one := AlgP.lin_one
  lin_hom := AlgP.lin_hom
  lin_adj := AlgP.lin_adj
  dv_lin := AlgP.dv_lin
  dv_single := AlgP.dv_single
  dv_comm := AlgP.dv_comm
  dv_hom := AlgP.dv_hom
  dv_hom_zero := AlgP.dv_hom_zero
  dv_on := AlgP.dv_on
  lin_le := AlgP.lin_le
  dv_le := AlgP.dv_le
  sum_rows := AlgP.sum_rows
  lin_proj := AlgP.lin_proj
  coeff_piP := AlgP.coeff_piP
  piP_hom := AlgP.piP_hom
  piP_sq := AlgP.piP_sq
  piP_le := AlgP.piP_le
  cp_hom := AlgP.cp_hom
  cp_on := AlgP.cp_on
  fis_cp := AlgP.fis_cp
  cp_oc := AlgP.cp_oc

end Moulin.Proof.Renyi
