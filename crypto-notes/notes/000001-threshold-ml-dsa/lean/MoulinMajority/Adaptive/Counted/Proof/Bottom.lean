import MoulinMajority.Adaptive.Counted.Proof.PlanTop
import MoulinMajority.Adaptive.Counted.Proof.BottomCode
/-! # The layers that end in MLWE, SelfTargetMSIS and a signature under the found key -/
namespace MoulinMajority.Adaptive.Code
open Common Cost Cost.Val Cost.Bottom
open Cost.Data (code)
variable {G : Setup} (k : Kit G)

theorem bottoms : Bottoms k := by
  have same (E) (i : Instance) : Ev E (code i) i (fun a w => w = code a) .id 12 := ⟨_, _, rfl, rfl, by decide⟩
  refine ⟨⟨⟨.pair .id .id, .comp .ask .fst, .id, accepts_made.code⟩, ?_, fun E β π L δ f _ _ u _ _ => ⟨_, ends (same E) ?_ fun a i w p => ?_⟩⟩,
    ⟨⟨.pair .id .id, .comp .ask .fst, .id, solves_made.code⟩, ?_, fun E β π L δ f _ _ u _ _ => ⟨_, ends (same E) ?_ fun a i w p => ?_⟩⟩,
    fun pre h => ⟨⟨.pair (.pair (.comp .snd .fst) .snd) .id, .comp .ask .fst, .id, (signs_made pre h).code⟩, ?_, fun E β π L δ f _ _ u _ _ =>
      ⟨_, ends (first := fun i => (i.1.2, i.2)) (fun i => ⟨_, _, rfl, rfl, by decide⟩) ?_ fun a i w p => ?_⟩⟩⟩
  any_goals exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  all_goals have := L.large
  any_goals unfold big; omega
  · exact (accepts_made.spec E 0 _ _ _ a i w (by unfold big; omega) p).mono (fun _ _ => id) (by beta_reduce; omega)
  · exact (solves_made.spec E 0 _ _ _ a i w (by unfold big; omega) p).mono (fun _ _ => id) (by beta_reduce; omega)
  · obtain rfl := p.1
    exact ((signs_made pre h).spec E _ _ a i (by unfold big; omega) p.2.1 p.2.2).mono (fun _ _ => id) (by beta_reduce; omega)
end MoulinMajority.Adaptive.Code
