import MoulinUnaided.Proof.Box.FrameRedraw
import MoulinUnaided.Proof.Box.NatRuns
import MoulinUnaided.Proof.Box.NatTakes
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {S S' S'' δ : Type}

theorem Batch.map_map (f : S → S') (g : S' → S'') (b : Batch S) : (b.map f).map g = b.map (g ∘ f) :=
  congrArg (Batch.mk _) (funext fun _ => Option.map_map ..)
theorem batch_law {r : Proof.Row} {nb : ℕ} {P : Finset (Party G)} {h : Party G} {x : Script G} {o : Batch (Sh G)} (hP : h ∈ P)
    (ho : x.out (batch r nb) = some o) (hx : x.True P (batch r nb)) (Ψ : Batch (Sh G) → δ) (out : Batch Fp → δ)
    (hΨ : ∀ o', o'.map (blind h) = o.map (blind h) → Ψ o' = out (o'.map (value P))) (μ : PMF δ) (N : ℝ≥0∞)
    (hT : ∀ F, (batch r nb).total x.view 0 (fun a _ =>
      if a.map (fun _ => (0 : Fp)) = o.map (fun _ => 0) then F (out a) else 0) = N * avg μ F) :
    (x.again P h (batch r nb) o).map Ψ = μ := by
  refine redraw_law hP (image_batching (value_one P) r nb) (image_batching (blind_one h) r nb)
    (image_batching (φ := (0 : Fp →ₗ[Fp] Unit)) rfl r nb) (takes_batching r nb) ho hx _ (fun x' o' _ e => ?_) Ψ out
    (fun o' e _ => hΨ o' e) hT
  have := congrArg (Batch.map fun _ => (0 : Fp)) e
  rw [Batch.map_map, Batch.map_map] at this
  rw [Batch.map_map]
  exact (and_iff_left this).symm
end MoulinUnaided.Box
