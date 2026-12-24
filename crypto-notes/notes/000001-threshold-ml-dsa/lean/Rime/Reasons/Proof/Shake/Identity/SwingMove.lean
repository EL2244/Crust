import Rime.Reasons.Proof.Shake.Identity.Plan
import Rime.Reasons.Proof.Shake.SwingMove
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (τ : Equiv.Perm VK)
namespace Shown
theorem runOf_move (use : Bool) (y : Model.Move ρ (marked W₀ lab σ)) (s : Swing.All ρ (marked W₀ lab σ)) :
    runOf C use y (Swing.moveAll τ s) = runOf C use y s := by cases y <;> rfl
theorem host_moveAt (m : ℕ)
    (h : Swing.Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (readingAt C m c).via (Swing.ren C τ)) (readingAt C m))
    (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s : Swing.All ρ (marked W₀ lab σ)) :
    flatBy C.L (readingAt C m) y (Swing.moveAll τ s) =
      (fun r => (r.1, Swing.moveAll τ r.2)) <$> (flatBy C.L (readingAt C m) y s).via (Swing.ren C τ) := by
  rw [flatBy, flatBy, via_map, via_serve, Functor.map_map]
  refine (congrArg _ (Swing.serve_move (f := Swing.moveRest τ) (h := fun x s => (stepBy (L := C.L) (readingAt C m) x s).via (Swing.ren C τ))
    (fun x s o => ?_) (Shake.Swing.Shown.relay_asks y n s.1) s.2)).trans (Functor.map_map ..)
  rcases x with (_ | x) | _
  · exact o.elim
  · simp only [stepBy, via_map, Swing.via_via, Functor.map_map]
    exact (congrArg _ (h.serve s.2.2.2 x.call (Swing.other_of o))).trans (Functor.map_map ..)
  · exact o.elim
theorem name_moveAt (m : ℕ) (p : Description (setting ρ (marked W₀ lab σ))) (s : Swing.All ρ (marked W₀ lab σ)) :
    flatBy C.L (readingAt C m) (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) (Swing.moveAll τ s) =
      (fun r => (r.1, Swing.moveAll τ r.2)) <$> (flatBy C.L (readingAt C m) (.name p) s).via (Swing.ren C τ) := by
  rw [flatBy, flatBy, Reasons.relay, Reasons.relay, quietly, quietly, Model.relay, Model.relay]
  by_cases l : p.name.length < 256
  · rw [dif_pos l, dif_pos (show (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l), serve_map, serve_map, serve_map, serve_map, send, send,
      serve_call, serve_call]
    simp only [stepBy, via_map, Swing.via_via, Functor.map_map]
    exact (congrArg _ (Swing.serve_name (K := fun c => (readingAt C m c).via (Swing.ren C τ)) s.2.2.2.2 p)).trans (Functor.map_map ..)
  · rw [dif_neg l, dif_neg (show ¬ (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l)]; rfl
theorem host_deadAt (m : ℕ) (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s : Swing.All ρ (marked W₀ lab σ))
    (d : Swing.Dead s.2.2.2.2) : Leaves (fun r => Swing.Dead r.2.2.2.2.2) (flatBy C.L (readingAt C m) y s) := by
  refine Whole.leaves_fmap (Swing.serve_keeps (D := fun s : Swing.Rest ρ (marked W₀ lab σ) => Swing.Dead s.2.2.2) (fun x s o d => ?_)
    (Shake.Swing.Shown.relay_asks y n s.1) s.2 d) fun _ c => c
  rcases x with (_ | x) | _
  · exact o.elim
  · exact Whole.leaves_fmap (Whole.leaves_through (Swing.serve_dead _ d _ (Swing.other_of o)) _) fun _ c => c
  · exact o.elim
end Shown
end Rime.Shake.Identity
