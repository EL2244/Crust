import Rime.BoundSessions.Proof.KeyGeneration.EndShapeTop
open Common.Hop Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Last Late Shape.right_map)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shape
export Rime.Keygen.Shape (Gives gives_any gives_bind gives_fail gives_ite gives_map gives_pure gives_stop gives_sure leaves_right leaves_serve right_map)
end Rime.BoundSessions.Keygen.Shape
noncomputable section
namespace Rime.BoundSessions.Wide.Swap
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T} {ρ : Key}
theorem act_keeps (h : s.rho₀ = ρ) (x : Keygen.Op T) : Gives (fun r => r.2.rho₀ = ρ) (act C' ld 13 s x) := by
  cases x
  case deal m x =>
    have h' : (if Late C' x then { s with past := m :: s.past } else s).rho₀ = ρ := by split_ifs <;> exact h
    unfold act
    refine gives_must fun _ => ?_
    dsimp only
    generalize (if Late C' x then { s with past := m :: s.past } else s) = s' at h' ⊢
    split_ifs
    · exact gives_bind (P := fun a => a.rho₀ = ρ) (gives_map fun _ => h') fun a u => gives_map fun _ => u
    · exact gives_map fun _ => h'
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact h
theorem answer_keeps (h : s.rho₀ = ρ) (x : Keygen.Op T) : Leaves (fun r => r.2.rho₀ = ρ) (Keygen.answer C' ld 13 x s) := by
  have r (x : Keygen.Op T) : Leaves (fun r => r.2.rho₀ = ρ) (Keygen.refuse C' ld 13 s x) := by
    unfold Keygen.refuse; split_ifs
    · exact h
    · exact leaves_bind (act_keeps (C' := C') h x) fun | some a, u => u a rfl | none, _ => h
  cases x
  case pub => exact leaves_map _ fun _ => h
  all_goals exact r _
theorem finish_keeps (x : Keygen.Op T) (s : Last T) (h : s.1.rho₀ = ρ) : Leaves (·.2.1.rho₀ = ρ) (finish C' ld x s) := by
  cases x <;> simp only [finish]
  case vs => exact h
  case showSi l =>
    split
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => h
    · exact h
  all_goals first
    | exact leaves_bind (leaves_via (answer_keeps h _)) fun _ e => e
    | exact leaves_map _ fun _ => h
variable {r : ℕ}
theorem inner_keeps : ∀ y (t : Last T), t.1.rho₀ = ρ → Leaves (·.2.1.rho₀ = ρ) ((bottom T C' ld).inner (upper C' ld T r).V y t)
  | .inl y, t, h => leaves_right (finish_keeps y t h)
  | .inr _, _, h => fun _ => h
theorem first_keeps (i : Dealt.Input G) : Leaves (·.2.2.1.rho₀ = i.1) ((toDealt T C' ld r).first i) :=
  leaves_bind (P := fun y : _ × Last T => y.2.1.rho₀ = i.1) (leaves_right (leaves_map _ fun _ => rfl)) fun _ h =>
    leaves_bind (leaves_serve (P := fun t : Last T => t.1.rho₀ = i.1) inner_keeps _ h) fun _ e => e
theorem host_keeps (x) (s : (toDealt T C' ld r).σ) (h : s.2.1.rho₀ = ρ) : Leaves (·.2.2.1.rho₀ = ρ) ((toDealt T C' ld r).host x s) :=
  leaves_bind (leaves_serve (P := fun t : Last T => t.1.rho₀ = ρ) inner_keeps _ h) fun _ e => e
theorem host_a (rho : Key) (s : (toDealt T C' ld r).σ) : (toDealt T C' ld r).host (.ora (.a rho)) s =
    if rho = s.2.1.rho₀ then .ret (s.2.1.A₀, s) else .ask (.inr (.inr (.inl (.a rho)))) fun A => .ret (A, s) := by
  have e : (toDealt T C' ld r).host (.ora (.a rho)) s = (·, s) <$> right (side (ask C' ld 13 (s.2.1.data.box T) (.a rho))) := by
    show _ <$> (right ((·, s.2) <$> answerOf C' ld s.2.1.data (.a rho)) >>= fun x => pure ((x.1, s.1), x.2)) = _
    rw [Shape.right_map]; simp only [bind_map_left]; exact _root_.map_bind ..
  by_cases h : rho = s.2.1.rho₀
  · have a : ask C' ld 13 (s.2.1.data.box T) (.a rho) = pure s.2.1.A₀ := if_pos ⟨by decide, h⟩
    exact (e.trans (congrArg (fun p => (·, s) <$> right (side p)) a)).trans (if_pos h).symm
  · have a : ask C' ld 13 (s.2.1.data.box T) (.a rho) = base (.a rho) := if_neg fun e => h e.2
    exact (e.trans (congrArg (fun p => (·, s) <$> right (side p)) a)).trans (if_neg h).symm
end Rime.BoundSessions.Wide.Swap
