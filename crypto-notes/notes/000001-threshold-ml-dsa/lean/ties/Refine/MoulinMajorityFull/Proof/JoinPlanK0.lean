import Refine.MoulinMajorityFull.Proof.JoinPlanStartPacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type}

theorem RoundPlanAll.k0 {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G} {k : Cont G β}
    (hk : t.slots = 0) (h : RoundPlanAll X view d t r k) : RoundPlan X view d t r k := by
  obtain ⟨I, a, b⟩ := h
  refine ⟨I, a, fun r q hI => ⟨(b r q hI).1, fun c p φ j s => ?_⟩⟩
  have T := (b r q hI).2 c p φ j s
  unfold TurnAll at T; unfold Turn
  dsimp only at T ⊢
  rw [Task.after_of_k hk] at T
  simp only [ite_self] at T
  rcases e : next X (q (some (c, p, φ))) (stepLine j) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | _ | _ | _ <;>
    rw [e] at T <;> try exact T
  obtain ⟨t1, t2, t3, t4⟩ := T
  refine ⟨t1, t2, t3, ?_⟩
  generalize view v = w at t4 ⊢
  cases w <;> first | exact t4 | exact t4.resolve_right fun u => u.2.1 hk

end Refine.MoulinMajorityFull
