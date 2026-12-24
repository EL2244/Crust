import Graupel.Moves.Proof.SoundStart
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # With looks at the PRF, the players make no clash before a rare event -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Function Common Common.Threshold Sound
variable {E : Evaluator} {L : Line} {kem : Kem} {Z : Type} {R : Z → Type}

/-- After the last step all names are hidden. -/
theorem upTo_five (read : (z : Spot L kem.CT) → Prog Z R z.Ans) : upTo (Shut 5) read = tabled read := by
  have all (h : Label L kem.CT) : Shut 5 h := by rcases h with _ | ⟨_, _ | _⟩ | ⟨_, _ | _, _⟩ | _ | _ <;> simp [Shut]
  simp only [upTo, all, if_true]
theorem sound : Sound := by
  intro S E L kem F A rel hL
  unfold level
  rw [upTo_five]
  refine chance_zero _ _ _ _ (checked F S rel) Phase (fun T y e => ?_) (fun T x s z j => ?_) (fun T a s z j => ?_) A
  · obtain ⟨k, e', rfl⟩ := (ends_map ..).1 e
    exact (phase_first T S rel e').via (by rintro (_ | _) _ <;> exact fun _ _ => id)
  · rcases x with (((_ | ⟨k, x⟩) | _ | _ | _) | _) | _
    any_goals exact (phase_host T S rel hL _ s z j).via (by rintro (_ | _) _ <;> exact fun _ _ => id)
    rintro _ _ h
    obtain ⟨_, -, e⟩ := (ends_map ..).1 h
    exact (Prod.mk.inj e).2 ▸ j
  · refine ((phase_last T S rel a s z).via (by rintro (_ | _) _ <;> exact fun _ _ => id)).mono ?_
    rintro b _ rfl w
    exact j.clean (of_decide_eq_true ((ends_pure ..).1 w).symm)
end Graupel.Reshare.Moves.Steady
