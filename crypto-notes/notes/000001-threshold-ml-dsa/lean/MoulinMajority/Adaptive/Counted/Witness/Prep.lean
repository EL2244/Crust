import MoulinMajority.Adaptive.Counted.Witness.PrepPacked
import MoulinMajority.Adaptive.Static.Proof.Programs.All
/-! # The messages and outputs before the commit point are short -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Front
variable {G : Setup}
attribute [local irreducible] Fine in
theorem fine_prep (hG : G.Fit) {t : Task G} (ht : t.Ok) (i : Party G) : FinePre t Result (t.plan.party t i) := by
  let _ := Bad.of (G := G) ∅
  have hs := participants_le hG ht
  unfold Plan.party
  refine (fine_exchange fun _ _ => said_sum hs past_zero).bind fun _ _ => ?_
  split_ifs with hk hn
  · exact fine_packed hs i (Packed.Ok.facts ⟨hG, ht, hk⟩)
  all_goals
    have F := planned G hG t ht (not_not.1 hk)
    refine (fine_exchange fun o _ => said_deal hs past_zero
      (fun j b => .ite (past_cut _ ((ceil_le ..).trans (count_le F b).1) ((ceil_le ..).trans (count_le F b).2)) past_zero) fun j hj b =>
      if_neg fun u => hj (mem_participants.2 ?_)).bind fun _ _ => ?_
    · have := u.2.1
      unfold Task.holders at this
      split at this
      · simp [(mem_sort _).1 this]
      · exact .inl (dealers_subset t (List.mem_toFinset.2 this))
  · refine fine_engine hs i F ?_ yields_ended
    rcases t with _ | ⟨S, key, K, k, w⟩ | _
    exacts [Nat.zero_le _, ht.2.2.2.2.1, Nat.zero_le _]
  · have out (b s v) : Short (t.plan.outputs t b s v) := past_cut _ (count_le F b).1 (count_le F b).2
    have pts (j o b) : Short (t.plan.points t j o b) := .ite (out _ _ _) past_zero
    refine (fine_exchange fun _ _ => said_sum hs past_zero).map fun _ _ j o x => ⟨?_, fun hx => ?_⟩
    · cases x
      case checkCoin => exact past_cut _ (by norm_num) (by norm_num)
      case blind => exact (pts _ _ _).skip _
      case keyMask => exact pts _ _ _
      case part => exact .ite (out _ _ _) past_zero
      all_goals exact past_zero
    · obtain ⟨τ, -, e⟩ := late_names hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl | rfl <;> rfl
end MoulinMajority.Adaptive.Counted.Witness
