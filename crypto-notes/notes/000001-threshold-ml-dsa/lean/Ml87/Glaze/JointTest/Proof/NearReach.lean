import Ml87.Glaze.JointTest.Proof.NearCarry
-- A copy of `JointTest.Proof.NearReach`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Failure at the pick does not read the tilted draw -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Function Classical
open Finset hiding image
namespace Proof
open Test
variable {T : Test} (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ))
theorem reaches_over {α : Type} (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player α) :
    T.reaches N deal (·.FailedAtPick) A ≤ (T.retilt t).reaches N deal (·.FailedAtPick) (A.over t) := by
  have run (κ : T.Known) (k : Key) (C : Caps) := within_serve (H := hostAll (T.signer κ (T.seen κ) N (pure k)) C k)
    (H' := fun x s => (carry t x).serve (hostAll ((T.retilt t).signer κ (T.seen κ) N (pure k)) C k) s)
    (fun s => (carried (Slot.over t) s.1, s.2)) (fun s => Low N s.1.1) (fun s => owing N (fun _ => 0) s.1.1)
    (fun s => by simp [owing]) (fun x s low => by
      rcases x with x | u | ⟨a, x⟩
      · refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => ⟨low, (zero_add _).le⟩⟩
        rw [carry, serve_call]; rfl
      · exact ⟨0, .refl _, low, (zero_add _).le⟩
      · obtain ⟨δ, w, l⟩ := route_over (F := id) t (Slot.over t) (fun _ => 0) (seen := (·.toSeen)) (seen' := (·.toSeen)) (fun _ => rfl)
          (new := fun A => { team := A }) (new' := fun A => { team := A }) (fun _ => rfl) (fun _ => le_rfl)
          (no := Act.refuse) (no' := Act.refuse) (fun x => by cases x <;> rfl) (run := T.act κ k) (run' := (T.retilt t).act κ k)
          (fun x z _ => ⟨0, .of_eq (act_over t κ k x z), leaves_seq (leaves_all _) (f := pure) (fun _ _ => (add_zero _).le) |>
            fun h => by rwa [bind_pure] at h⟩) a x s.1 low
        refine ⟨δ, ?_, leaves_seq (leaves_served l _ _) fun r h => h⟩
        have := (w.serve (answerAll C k.pub.pk) s.2).map fun r => (r.1.1, r.1.2, r.2)
        rw [carry, serve_map, serve_call]
        simp only [serve_map, hostAll, Functor.map_map] at this ⊢
        exact this) (A (T.seen κ)) ((fun _ => none, 0), []) fun _ _ => rfl
  unfold reaches
  refine (Within.pr (δ := 0) ?_).1.trans (add_zero _).le
  simp only [play, bind_assoc, pure_bind]
  refine .draw _ fun a => .draw _ fun d => ?_
  have := (run d.1 (a, d.2) ⟨N.a, 64, 0⟩).before fun r =>
    (pure (∃ a z, r.2.1.1 a = some z ∧ Slot.FailedAtPick (T := T.retilt t) z) : P Prop)
  rw [bind_map_left, ← serve_via] at this
  refine (Within.of_eq (congrArg _ (funext fun r => congrArg _ (propext ?_)))).trans this |>.mono (by simp [owing])
  simp only [carried, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, z, e, h⟩ => ⟨a, _, ⟨z, e, rfl⟩, h⟩, fun ⟨a, _, ⟨z, e, rfl⟩, h⟩ => ⟨a, z, e, h⟩⟩
end Proof
end JointTest
