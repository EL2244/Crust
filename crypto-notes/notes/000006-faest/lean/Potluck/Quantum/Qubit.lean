import Potluck.Spec.Laws.Qubit
import Faest.QProof.Run
import Faest.Proof.ProbSim
/-! The two halves of a state with one more qubit. -/
namespace Faest.Quantum
variable {d : Nat}

theorem sum_join (f : Fin (d + d) → Rat) : lsum (List.finRange (d + d)) f =
    lsum (List.finRange d) fun v => f (join false v) + f (join true v) := by
  have inj : ∀ b (u v : Fin d), join b u = join b v → u = v := fun b u v h => by simpa using congrArg rest h
  have hp : ((List.finRange d).map (join false) ++ (List.finRange d).map (join true)).Perm (List.finRange (d + d)) := by
    refine perm_elems (List.nodup_append.2 ⟨nodup_map_of_inj Enum.nodup (inj _), nodup_map_of_inj Enum.nodup (inj _), ?_⟩) fun w => ?_
    · simp only [List.mem_map]
      rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ h
      simpa using congrArg qubit h
    · rw [← join_rest w]
      cases qubit w
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange _))
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))
  rw [← lsum_perm hp, lsum_append, lsum_map, lsum_map, lsum_add]

def half (b : Bool) (ψ : QState (d + d)) : QState d := fun v => ψ (join b v)

theorem qnorm_half (ψ : QState (d + d)) : qnorm ψ = qnorm (half false ψ) + qnorm (half true ψ) := by
  simp only [qnorm_eq]; rw [sum_join, lsum_add]; rfl

theorem half_onRest (b U) (ψ : QState (d + d)) : half b (applyGate (onRest U) ψ) = applyGate U (half b ψ) := by
  funext v
  simp only [half, applyGate_eq]; rw [sum_join]
  refine lsum_congr fun u _ => ?_
  cases b <;> simp [onRest] <;> grind

end Faest.Quantum
