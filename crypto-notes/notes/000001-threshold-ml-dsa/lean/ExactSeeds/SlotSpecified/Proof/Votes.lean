import ExactSeeds.SlotSpecified.Statement.Votes
import ExactSeeds.SlotSpecified.Proof.Further
import ExactSeeds.SlotBatch.Proof.Joined.Votes
/-! # A forgery on a message with too few approvals wins the game on the engine as specified -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SeedEngine.Specified (above)
open ExactSeeds.Proof (leaves_map leaves_serve Alike)
open Joined.Proof (AllFair)

theorem votes : Votes := by
  intro H Γ G S Z P T F C cap k hk
  have both {B : Type} {RB : B → Type} (A : Attacker Z P RB) : Alike (· → ·) (above T S.X (filling Z.fill₀) F (outvoting H C cap k A))
      (keyed H C cap false T F A) := by
    refine Alike.aside (Alike.first (Alike.first ?_ _ _) _ _)
    refine Alike.after (leaves_serve (I := fun s : S.Memory × ((kid : S.Kid) → Store Z kid) => ∀ kid, AllFair (s.2 kid).1.1)
      (fun c s h => CountWhole.parties_leaves (I := fun w : (kid : S.Kid) → Store Z kid => ∀ kid, AllFair (w kid).1.1)
        (fun kid key x w i => ?_) c h) A fun _ _ _ hx => absurd hx List.not_mem_nil)
      fun y f => .ret fun w => ⟨w.1, w.2.1, w.2.2.1, Joined.Proof.Votes.unsigned (f _) hk w.2.2.2⟩
    refine leaves_map (leaves_map (P := fun y => AllFair y.1.2.1) (P' := fun y => AllFair y.2.1.1)
      (Joined.Proof.Label.leaves_serve_result (fair_tenant _ _ key x (i kid)) _ _) fun _ f => f) fun y f kid' => ?_
    by_cases e : kid' = kid
    · subst e; simpa only [update_self] using f
    · simpa only [update_of_ne e] using i kid'
  exact ⟨fun W D A => (Alike.same _ fun _ => ((both A).via _).first _ _).pr_le _, fun D A => ((both A).first _ _).pr_le _⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
