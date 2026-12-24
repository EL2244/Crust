import Rep3.Protocol.Complete
import Rep3.Spec.RealSanity
/-! Completeness, in the form that the end-to-end game uses. -/
namespace Faest.Rep3.Three
open E2E.Sanity (Completes sweep)

theorem completes {P : Program} {choice : Bits → Choice} {B ident} (valid : (choice ident).Valid P B) :
    ∃ schedule, Completes (protocol P.inputs choice) P ident schedule := by
  obtain ⟨n, k⟩ := finishes P choice B ident valid
  refine ⟨(List.replicate n sweep).flatten, fun expand fresh input => (k input _ ?_ expand fresh).imp (· 0) id⟩
  refine ⟨_, _, congrArg (_ ++ ·) List.map_flatten, fun i => ?_, by simp, fun g m i j ne => ?_⟩
  · rcases party_cases 0 i with rfl | rfl | rfl <;> rfl
  · rw [List.map_replicate] at m
    rw [List.eq_of_mem_replicate m]
    exact List.mem_map.2 ⟨(i, j), (by decide : ∀ i j : Party, i ≠ j → (i, j) ∈ sweep) i j ne, rfl⟩

end Faest.Rep3.Three
