import Rime.Proof.Shake.Relabel
import Rime.Reasons.Statement.Shake.Reductions
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {σ α VK : Type}
variable {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ)
namespace Shown
def relabel : Layer (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ))
    (Keys ρ (marked W₀ lab σ)) (_root_.Rime.Reasons.Replies (full C) ShownValues) (Model.Output ρ (marked W₀ lab σ)) where
  σ := (Fin ρ.n → Option Key) × Option (Equiv.Perm VK)
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk' := let xi := fun j => (vk' j).map (seedOf C.w.vk)
    (fun vk => (vk, xi, carrier vk vk')) <$> called (each ρ.n fun j => (xi j).elim (pure none) fun y => some <$> S.key y)
  host
    | .inl (.inl z), s => (·, s) <$> called (swap C (s.2.getD 1) z)
    | .inl (.inr (.name p)), s => s.2.elim (.ret (((), .none), s)) fun τ => .ask (.inl (.inr (.name (turn τ p)))) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.inr y)) fun r => .ret (r, s)
    | .inr (j, y, rnd), s => (·, s) <$> (s.1 j).elim (pure none) fun xi => called ((S.sign xi y.1 y.2 rnd).via (swap C (s.2.getD 1)))
  last f _ := pure f
end Shown
variable {C} (i : Injective C.w.vk)
include i
namespace Shown
theorem relabel_host (x) (s : (Fin ρ.n → Option Key) × Option (List (VK × VK))) :
    (relabel C S).host x (s.1, s.2.map product) = (fun r => (r.1, r.2.1, r.2.2.map product)) <$> (rekey C S).host x s := by
  rcases x with (z | y) | ⟨j, y, rnd⟩
  · refine Eq.trans ?_ (Functor.map_map (f := Above ρ (marked W₀ lab σ) C.L) ..).symm
    rw [asking_eq i]; rfl
  · cases y
    case name p =>
      obtain ⟨xi, _ | l⟩ := s
      · rfl
      · have : turn (G := setting ρ (marked W₀ lab σ)) (product l) p = ⟨p.name, carry C.w.vk l ∘ p.keys⟩ := by rw [carry_eq i]; rfl
        exact congrArg (fun q => (Prog.ask (.inl (.inr (.name q))) fun r => .ret (r, xi, some (product l)) :
          Above ρ _ C.L ((Unit × ShownValues) × (Fin ρ.n → Option Key) × Option (Equiv.Perm VK)))) this
    all_goals rfl
  · refine Eq.trans ?_ (Functor.map_map (f := Above ρ (marked W₀ lab σ) C.L) ..).symm
    rw [asking_eq i]; rfl
theorem rekey_run (X) : (rekey C S).run X = (relabel C S).run X := funext fun vk' => by
  refine congrArg (aside _) ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun vk => ?_)) (bind_map_left ..).symm)
  have := serve_state (h := (rekey C S).host) (h' := (relabel C S).host) (fun s => (s.1, s.2.map product)) (relabel_host S i) (X vk)
    (fun j => (vk' j).map (seedOf C.w.vk), carrying C.w.vk vk vk')
  have e : carrier vk vk' = (carrying C.w.vk vk vk').map product := congrArg _ (carrying_eq i).symm
  refine Eq.trans ?_ (congrArg (fun o => (X vk).serve (relabel C S).host (fun j => (vk' j).map (seedOf C.w.vk), o) >>=
    fun r => (relabel C S).last r.1 r.2) e).symm
  refine Eq.trans ?_ (congrArg (fun p : Above ρ _ C.L (_ × (relabel C S).σ) => p >>= fun r => (relabel C S).last r.1 r.2) this).symm
  exact (bind_map_left (fun r : _ × (rekey C S).σ => (r.1, r.2.1, r.2.2.map product)) _ fun r => (relabel C S).last r.1 r.2).symm
end Shown
end Rime.Shake
