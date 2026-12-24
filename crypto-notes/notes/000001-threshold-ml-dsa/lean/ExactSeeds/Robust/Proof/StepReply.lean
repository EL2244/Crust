import ExactSeeds.Robust.Proof.StepReplyRest
/-! The reply to a round. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup Setup.Taking

variable (X : Setup) (μ : X.G.Streams)
theorem step_reply (i au n e root list) : StepAt X μ (.inr (.reply i au n e root list)) := by
  rintro ⟨⟨m, s⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ I
  obtain rfl : m' = m := I.mem
  obtain rfl : T' = T := I.table
  refine Coupled.map (Coupled.mono (Rel := Ended μ m' T') ?_
    (fun r r' h => h.imp (fun b => b.imp_right fun b => b.elim (fun ⟨_, k, _⟩ => by cases k) .inr) id) le_rfl le_rfl)
  rcases run : (m'.tasks au i)[n]? with _ | _ | u
  · simp only [leftFront, rightFront, front, run]
    exact .pure (.inr ⟨rfl, I⟩)
  · simp only [leftFront, rightFront, front, run]
    exact .pure (.inr ⟨rfl, I⟩)
  simp only [leftFront, rightFront, front, run]
  by_cases q : u.Reveals X.t
  swap
  · rw [if_neg q, if_neg q]
    exact both_takes I run (fun h => (q h).elim) (fun _ => q) fun _ _ => rfl
  rw [if_pos q, if_pos q]
  rcases list with _ | E
  · simp only [Option.elim, pure_bind, ne_eq, reduceCtorEq, not_false_eq_true, if_true]
    exact (both_closes I run).mono (fun _ _ => .inr) le_rfl le_rfl
  simp only [Option.elim, lawWith_seq]
  refine coupled_bind (both_test I run q E) ?_
  rintro _ _ ⟨ok, s₁, x₁, T₁, rfl, rfl, b, J, w⟩
  by_cases h : ok = some True
  · rw [if_neg (not_not.2 h), if_neg (not_not.2 h)]
    cases au
    · exact both_takes J run (w h) nofun b
    · exact .pure (.inr ⟨rfl, inv_shut_audit J⟩)
  · rw [if_pos h, if_pos h]
    exact (both_closes J run).mono (fun _ _ => .inr) le_rfl le_rfl
end ExactSeeds.Robust.Proof
