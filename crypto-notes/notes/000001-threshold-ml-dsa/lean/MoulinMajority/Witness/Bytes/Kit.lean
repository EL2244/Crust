import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Bytes.Spec
import MoulinMajority.Witness.OnBytes.Uni
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

theorem plain_caps_kem : plainKem.fail ≤ 1 / 2 ^ 174 ∧ plainKem.clash ≤ 1 / 2 ^ 255 := by
  refine ⟨by rw [plain_fail]; positivity, plain_clash.trans ?_⟩
  rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
  norm_num

theorem kits : Kits := by
  refine ⟨small 1, plainKit, plain_ok, fun M hM => ?_, plain_fail, plain_clash, rfl, small_on_zero 1, rfl, by
    rw [small_card 1]; simp [small, Setup.f]⟩
  have hh : #(univ.filter fun h : Party (small 1) => plainKit.host h = h) ≤ 2 ^ 20 := by
    refine (card_le_univ _).trans ?_
    simp [small]
  exact ⟨by simp [small], by simp [small], by simp [small], by simp [small], hM.trans (by norm_num), by simp [plainKit],
    hh, plain_caps_kem.1, plain_caps_kem.2⟩

theorem uni_hosts (m r : ℕ) : #(univ.filter fun h : Party (uniSetup m r) => (uniKit m r).host h = h) = m := by
  have e : (univ.filter fun h : Party (uniSetup m r) => (uniKit m r).host h = h) = univ.image (hostSeat m r) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_image, uni_host_fixed, Set.mem_range]
  rw [e, card_image_of_injective _ hostSeat_inj, card_univ, Fintype.card_fin]

theorem composed : Composed := by
  intro m r hm
  refine ⟨uniSetup m r, uniKit m r, hostSeat m r, uni_kit_ok, fun M hM => ?_, rfl, hostSeat_inj, uni_host_fixed, fun x hx => ?_⟩
  · exact ⟨by simp [uniSetup], by simp [uniSetup], by simp [uniSetup], by simp [uniSetup], hM.trans (by norm_num),
      by simp [uniKit], (uni_hosts m r).le.trans hm, plain_caps_kem.1, plain_caps_kem.2⟩
  · refine ⟨univ.image (fun c : Fin r => rosterOfShape ⟨x, hx⟩ c), ?_, ?_⟩
    · rw [card_image_of_injective]
      · simp
      · intro a b h
        simp only [rosterOfShape] at h
        have := (enum m r).injective (Fin.ext (by omega) : enum m r (⟨x, hx⟩, a) = enum m r (⟨x, hx⟩, b))
        exact (Prod.mk.inj this).2
    · intro ρ hρ
      obtain ⟨c, -, rfl⟩ := mem_image.1 hρ
      exact shaped_at ⟨x, hx⟩ c
end MoulinMajority.OnBytes.Witness
