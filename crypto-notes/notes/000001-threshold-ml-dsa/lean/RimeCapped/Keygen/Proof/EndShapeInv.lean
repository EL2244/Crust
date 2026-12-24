import RimeCapped.Keygen.Proof.EndShapeTac
import RimeCapped.Keygen.Proof.EndSpec
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Shape
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T}
structure Capped (ld : Party G) (s : Box' T) : Prop where
  image : ∀ x ∈ s.image, x.2.1.length = (dealtBy ld).length ∧ x.2.2.2.length = (dealtBy ld).length
theorem Capped.fits (h : Capped ld s) : s.data.Fits ld := h.image
theorem capped_deal (h : Capped ld s) m x : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.deal m x)) := by
  unfold act
  refine gives_must fun _ => ?_
  dsimp only
  split_ifs <;> exact gives_map fun _ => ⟨h.1⟩
theorem capped_image (h : Capped ld s) V ims : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.image V ims)) := by
  unfold act
  refine gives_must fun e => gives_any fun _ => gives_any fun _ => gives_any fun _ => ?_
  dsimp only; rw [if_pos (by decide)]
  refine gives_bind (P := fun r => r.2.length = (dealtBy ld).length) (gives_map fun _ => List.length_ofFn) fun r u =>
    gives_pure ⟨fun x hx => ?_⟩
  cases hx; exact ⟨by simp [e.2], u⟩
theorem act_capped (h : Capped ld s) (x : Op T) : Gives (fun r => Capped ld r.2) (act C' ld 13 s x) := by
  cases x
  case deal => exact capped_deal h ..
  case image => exact capped_image h ..
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact ⟨h.1⟩
theorem answer_capped (h : Capped ld s) (x : Op T) : Leaves (fun r => Capped ld r.2) (answer C' ld 13 x s) := by
  have r (x : Op T) : Leaves (fun r => Capped ld r.2) (refuse C' ld 13 s x) := by
    unfold refuse; split_ifs
    · exact h
    · exact leaves_bind (act_capped (C' := C') h x) fun | some a, u => u a rfl | none, _ => ⟨h.1⟩
  cases x
  case pub => exact leaves_map _ fun _ => h
  all_goals exact r _
end RimeCapped.Keygen.Hops.Shape
