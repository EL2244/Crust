import Rime.Proof.Shake.SwingMove
import Rime.Reasons.Proof.Shake.SwingChain
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Swing
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK Q Z S S' : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
namespace Shown
theorem relay_asks {W : World ρ.n} {O : Type} {Rep : O → Type} (y : Model.Move ρ W) (n : ∀ p, y ≠ .name p) (L : Links) :
    Asks Unnamed (Reasons.relay (Rep := Rep) y L) := by
  cases y
  case deliver | recover => exact ⟨trivial, fun _ => trivial⟩
  all_goals exact (Swing.relay_asks _ n L).bind fun _ => trivial
end Shown
variable {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (use : Bool) (τ : Equiv.Perm VK)
namespace Shown
variable (C) in
def low' (c : (Whole.Hash ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty) (s : Rest ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (Two (Lower ρ (marked W₀ lab σ) (Whole.Hash.Ans C.L)) Nothing c × Rest ρ (marked W₀ lab σ)) := lowHost C use c s
theorem low_send (y : Send ρ (marked W₀ lab σ)) (s) : low' C use (.inl (.inr y)) s = step C y s := lowHost_send ..
variable (C) in
def flat (y : Model.Move ρ (marked W₀ lab σ)) (s : All ρ (marked W₀ lab σ)) : Prog Ground (GroundAns C) (Told ShownValues y × All ρ (marked W₀ lab σ)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Reasons.relay (Rep := Whole.Hash.Ans C.L) y s.1).serve (low' C use) s.2
theorem chain_flat (y s) : Shown.grounded C use ((Shown.chain C use).host (.inr y) s) = flat C use y s := chain_host ..
theorem found_ends (i f s) : Shown.found C use i f s = ends C use i f s := congrArg _ (chain_last ..)
end Shown
variable (h : Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading C c).via (ren C τ)) (reading C))
include h
namespace Shown
theorem host_move (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s) :
    flat C use y (moveAll τ s) = (fun r => (r.1, moveAll τ r.2)) <$> (flat C use y s).via (ren C τ) := by
  rw [flat, flat, via_map, via_serve, Functor.map_map]
  refine (congrArg _ (serve_move (f := moveRest τ) (h := fun x s => (low' C use x s).via (ren C τ)) (fun x s o => ?_)
    (relay_asks y n s.1) s.2)).trans (Functor.map_map ..)
  rcases x with (_ | x) | _
  · exact o.elim
  · rw [low_send, low_send, step, step, via_map, via_via, Functor.map_map]
    exact (congrArg _ (h.serve s.2.2.2 x.call (other_of o))).trans (Functor.map_map ..)
  · exact o.elim
omit h in
theorem name_move (p : Description (setting ρ (marked W₀ lab σ))) (s) : flat C use (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) (moveAll τ s) =
    (fun r => (r.1, moveAll τ r.2)) <$> (flat C use (.name p) s).via (ren C τ) := by
  rw [flat, flat, Reasons.relay, Reasons.relay, quietly, quietly, Model.relay, Model.relay]
  by_cases l : p.name.length < 256
  · rw [dif_pos l, dif_pos (show (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l), serve_map, serve_map, serve_map, serve_map, send, send,
      serve_call, serve_call, low_send, low_send, step, step]
    simp only [via_map, via_via, Functor.map_map]
    exact (congrArg _ (serve_name (K := fun c => (reading C c).via (ren C τ)) s.2.2.2.2 p)).trans (Functor.map_map ..)
  · rw [dif_neg l, dif_neg (show ¬ (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l)]; rfl
end Shown
omit h
namespace Shown
theorem host_dead (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s) (d : Dead s.2.2.2.2) :
    Leaves (fun r => Dead r.2.2.2.2.2) (flat C use y s) := by
  refine Whole.leaves_fmap (serve_keeps (D := fun s : Rest ρ (marked W₀ lab σ) => Dead s.2.2.2) (fun x s o d => ?_)
    (relay_asks y n s.1) s.2 d) fun _ c => c
  rcases x with (_ | x) | _
  · exact o.elim
  · rw [low_send]
    exact Whole.leaves_fmap (Whole.leaves_through (serve_dead _ d _ (other_of o)) _) fun _ c => c
  · exact o.elim
end Shown
end Rime.Shake.Swing
