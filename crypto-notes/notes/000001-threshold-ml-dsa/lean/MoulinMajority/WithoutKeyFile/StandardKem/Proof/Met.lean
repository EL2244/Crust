import MoulinMajority.WithoutKeyFile.StandardKem.Joined
import MoulinMajority.StandardKem.Proof.Step
import MoulinMajority.Witness.OnBytes.Uni
/-! # The premises are met -/
open MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.StandardKem
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.StandardKem
variable {G : Setup} {k : Kit G}

open ByteMove.Wit in
theorem met_at (m : ℕ) (hm : m ≤ 2 ^ 20) : Caps (uniKit m 1) (2 ^ 73) ∧ #{p | (uniKit m 1).host p = p} = m := by
  have e : (univ.filter fun h : Party (uniSetup m 1) => (uniKit m 1).host h = h) = univ.image (hostSeat m 1) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_image, uni_host_fixed, Set.mem_range]
  have c : #{p | (uniKit m 1).host p = p} = m := by rw [e, card_image_of_injective _ hostSeat_inj, card_univ, Fintype.card_fin]
  exact ⟨⟨by simp [uniSetup], by simp [uniSetup], by simp [uniSetup], by simp [uniSetup], le_rfl, by simp [uniKit], c.le.trans hm,
    plain_fail.trans_le (by norm_num), plain_clash.trans (by norm_num)⟩, c⟩
open ByteMove.Wit in
theorem met_all : Met := fun m hm => ⟨_, uniKit m 1, uni_kit_ok, (met_at m hm).1, rfl, rfl, (met_at m hm).2,
  (spreadFloor _).2.1 fun _ _ _ e => List.ofFn_injective (List.append_cancel_right e)⟩
end MoulinMajority.WithoutKeyFile.StandardKem
