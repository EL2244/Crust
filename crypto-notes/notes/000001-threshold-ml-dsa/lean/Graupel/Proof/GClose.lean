import Graupel.Proof.GCloseData
import Graupel.Proof.GLawGSrcTr
import Graupel.Proof.GLawGVCGen
import Graupel.Proof.GNormC
open Finset
namespace Mldsa.LawG.At120.Close
open Mldsa.LawG.VC
set_option maxRecDepth 100000

theorem checked : OK 7 20480 448 bounds record where
  gb0 := by decide +kernel
  gb1 := by decide +kernel
  bs := by decide +kernel
  signs := by decide +kernel
  q_pos := by decide +kernel
  N_pos := by decide +kernel
  hη1 := by decide +kernel
  hμ := by decide +kernel
  hω := by decide +kernel
  heb := by decide +kernel
  tc_pos := by decide +kernel
  tt_pos := by decide +kernel
  tc_lt := by decide +kernel
  hmc := by decide +kernel
  t_pos := by decide +kernel
  t_mono := by decide +kernel
  W_mono := by decide +kernel
  W_one := by decide +kernel
  tau_lt := by decide +kernel
  hdel := by decide +kernel
  hsW := by decide +kernel
  hξ := by decide +kernel
  hχ := by decide +kernel
  hα1 := by decide +kernel
  hD := by decide +kernel
  hL := by decide +kernel
  hsr := by decide +kernel
  hα3 := by decide +kernel
  hs0 := by decide +kernel
  hσ := by decide +kernel
  heps := by decide +kernel

noncomputable abbrev norms : Ad.NormC (Option (Fin 4)) := Ad.SrcP.transfer ncU (1 / 14000) (1 / 2 ^ 49) 200

theorem norms_N : ∀ o, norms.N o = ((record.Nq o : ℚ) : ℝ)
  | none => by simp [norms, Ad.SrcP.transfer, record]
  | some π => by fin_cases π <;> simp [norms, Ad.SrcP.transfer, record, ncU]

noncomputable def closed {c : Ad.StepC} (hc : StepLe bounds c) : Lb.Close 7 20480 448 record.gb record.η1 record.m0 record.v0 c norms
    record.s0 record.sig record.eps :=
  close_of checked hc ⟨by exact_mod_cast checked.gb0, le_rfl⟩ ⟨by exact_mod_cast checked.hη1.1, le_rfl⟩
    ⟨by exact_mod_cast checked.hμ.2.2.1, le_rfl⟩ ⟨by exact_mod_cast checked.hμ.2.2.2.1, le_rfl⟩ norms
    (fun o => by cases o <;> rfl) norms_N rfl (fun _ _ => rfl) (by simp [norms, Ad.SrcP.transfer, record, ncU])

end Mldsa.LawG.At120.Close
