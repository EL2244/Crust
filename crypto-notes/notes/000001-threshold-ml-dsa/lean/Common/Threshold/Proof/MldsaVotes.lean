import Common.Threshold.Proof.Mldsa
import Common.Threshold.Proof.GiveUp
import Common.Threshold.Proof.MldsaUsual
import Common.Threshold.Proof.VotesForge
import Common.Threshold.Proof.VotesMix
/-! # Proofs on the votes over ML-DSA-65 -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Common

theorem mldsa_votes_reach : MldsaVotesReach := fun full L _ code C r hL hd =>
  votes_reach_random Bytes (fun _ => Out) _ (World.rom.mldsa full Stock.key L 55) code (fun _ => unif Out) C r _
    (mldsa_plain full Stock.key L 55) (mldsa_signs_except full L _ hL) hd

theorem mldsa_votes_meet : MldsaVotesMeet := by
  intro full L Γ E
  have hD : DetVerifier Γ := mldsa_plain full Stock.key L 55
  have cnt : ∀ z : Bytes, Countable Out := fun _ => inferInstance
  refine ⟨fun N code C => ⟨fun q s h hn => ?_, (votes_explain Bytes (fun _ => Out) N Γ code C hD).2 cnt _, fun hc A => ?_⟩,
    fun code m hL => ?_⟩
  · obtain ⟨c, r, u⟩ := mldsa_signs_under_usual full L (h + (2 * L + 4) * (N + s)) (by nlinarith)
    have := votes_meet_random Bytes (fun _ => Out) N Γ code (fun _ => unif Out) C (Usual full) _ _ q s h _ hD c
      (by positivity) r u
    rwa [mul_one_div] at this
  · exact ((votes_unforgeable Bytes (fun _ => Out) N Γ code fair C A hc hD).2 (voteModel code fair).allows).2 cnt _
  · exact ((votes_fail_level_two Bytes (fun _ => Out) Γ code m _ 2 le_rfl hD).2 cnt _ (mldsa_signs_except full L _ hL)).1
end Common.Threshold.Witness
