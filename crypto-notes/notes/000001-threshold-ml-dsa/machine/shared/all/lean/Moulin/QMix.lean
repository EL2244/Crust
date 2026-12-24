import Moulin.QMixA
import Moulin.QMixB
import Moulin.QMixC
/-! From chunks of 64 bytes to answers of type Big, in superposition. -/
namespace Threshold.Moulin
open Skel Skel.Q E2E E2E.RO Fields MM Spec Classical

theorem tilt_le [DecidableEq XQ] {R : Reg XQ Y} (T : QP R XQ Y Bool) {n : Nat} (hT : T.Budget (fun _ => 1) 1 n) {η : Rat} (hη : 0 < η) :
    val (univ Y) [] T ≤ (1 + η) * runP (onto askP (T.den id)) ind + (1 + η⁻¹) * (n / 2 ^ 142) ^ 2 := by
  have e : 2 * (n : Rat) * (1 / 2 ^ 143) = n / 2 ^ 142 := by
    have : (2 : Rat) * (1 / 2 ^ 143) = ((2 : Rat) ^ 142)⁻¹ := by decide +kernel
    rw [Rat.div_def (n : Rat), ← this, Rat.mul_comm 2, Rat.mul_assoc]
  rw [← e]
  exact Blk.tilt_groups (uA := univ Y) (uB := univ Big) (F := 1 + 1 / 2 ^ 144) (fun z => (route z).1) (fun z => (route z).2)
    ⟨nodup_univ, mem_univ⟩ ⟨nodup_univ, mem_univ⟩ (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
    (fun x => let ⟨put, a, b, c⟩ := Blk.puts x; ⟨put, Blk.swap_E put a, b, c⟩) (by decide +kernel) (by decide +kernel) hη (by decide +kernel)
    Blk.near T hT
end Threshold.Moulin
