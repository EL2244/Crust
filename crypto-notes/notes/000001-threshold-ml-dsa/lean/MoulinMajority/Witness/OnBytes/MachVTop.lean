import MoulinMajority.Witness.OnBytes.MachSFirst
import MoulinMajority.Witness.OnBytes.MachSLen
import MoulinMajority.Witness.OnBytes.MachStep
import MoulinMajority.Witness.OnBytes.MachTable
noncomputable section
namespace MoulinMajority.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.Approvals (Does)

theorem machv_machine : Machine := by
  refine ⟨kit_ok', fun g T rid wd hP hw => ?_⟩
  obtain ⟨S, hS⟩ := streams_exist g T wd hw
  refine ⟨machTab S g (machH rid), machH rid, machLow S g (machH rid), mach_fair S g _, mach_hash_rid rid,
    fun q m r m' h => h, fun m => rfl, ?_, machv_step_inl S g _ T wd hP hS, ?_, ?_⟩
  · obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab S g (machH rid))
    refine ⟨pk, m, hmem, hk, hcore, ?_⟩
    show 6 ≤ kit.m - m.2.2.2.length
    rw [hring]
    simp [kit]
  · intro l r p m e y z he hd
    exact ⟨(((), z), m.2), machs_next (machTab S g (machH rid)) g (machv_oraTab S g _) l e he r p m.1.2 m.2 y z hd, rfl,
      le_refl _, le_rfl⟩
  · intro l m e keys d z he hd hs hr
    exact ⟨_, _, machs_stop (machTab S g (machH rid)) g (machv_oraTab S g _) l e he m.1.2 m.2 keys d z hd,
      machs_stop_len m.2 l hs hr⟩
end MoulinMajority.ByteMove.Run
