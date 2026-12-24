import Rime.BoundSessions.Proof.KeyGeneration.EndShapeTop
import Rime.Proof.ExpandA.PatchKeep
open Common.Hop Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Last Late)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shape
export Rime.Keygen.Shape (Gives gives_any gives_bind gives_fail gives_ite gives_map gives_pure gives_stop gives_sure leaves_right leaves_serve)
end Rime.BoundSessions.Keygen.Shape
namespace Rime.BoundSessions.Wide.Patched
export Rime.Wide.Patched (start)
end Rime.BoundSessions.Wide.Patched
noncomputable section
namespace Rime.BoundSessions.Wide.Patched
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T} {ρ : Key × Mat}
theorem act_keeps (h : start s = ρ) (x : Keygen.Op T) : Gives (fun r => start r.2 = ρ) (act C' ld 13 s x) := by
  cases x
  case deal m x =>
    have h' : start (if Late C' x then { s with past := m :: s.past } else s) = ρ := by split_ifs <;> exact h
    unfold act
    refine gives_must fun _ => ?_
    dsimp only
    generalize (if Late C' x then { s with past := m :: s.past } else s) = s' at h' ⊢
    split_ifs
    · exact gives_bind (P := fun a => start a = ρ) (gives_map fun _ => h') fun a u => gives_map fun _ => u
    · exact gives_map fun _ => h'
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact h
theorem answer_keeps (h : start s = ρ) (x : Keygen.Op T) : Leaves (fun r => start r.2 = ρ) (Keygen.answer C' ld 13 x s) := by
  have r (x : Keygen.Op T) : Leaves (fun r => start r.2 = ρ) (Keygen.refuse C' ld 13 s x) := by
    unfold Keygen.refuse; split_ifs
    · exact h
    · exact leaves_bind (act_keeps (C' := C') h x) fun | some a, u => u a rfl | none, _ => h
  cases x
  case pub => exact leaves_map _ fun _ => h
  all_goals exact r _
theorem finish_keeps (x : Keygen.Op T) (s : Last T) (h : start s.1 = ρ) : Leaves (start ·.2.1 = ρ) (finish C' ld x s) := by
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
theorem inner_keeps : ∀ y (t : Last T), start t.1 = ρ → Leaves (start ·.2.1 = ρ) ((bottom T C' ld).inner (upper C' ld T r).V y t)
  | .inl y, t, h => leaves_right (finish_keeps y t h)
  | .inr _, _, h => fun _ => h
theorem first_keeps (i : Dealt.Input G) : Leaves (start ·.2.2.1 = (i.1, i.2.1)) ((toDealt T C' ld r).first i) :=
  leaves_bind (P := fun y : _ × Last T => start y.2.1 = (i.1, i.2.1)) (leaves_right (leaves_map _ fun _ => rfl)) fun _ h =>
    leaves_bind (leaves_serve (P := fun t : Last T => start t.1 = (i.1, i.2.1)) inner_keeps _ h) fun _ e => e
theorem host_keeps (x) (s : (toDealt T C' ld r).σ) (h : start s.2.1 = ρ) : Leaves (start ·.2.2.1 = ρ) ((toDealt T C' ld r).host x s) :=
  leaves_bind (leaves_serve (P := fun t : Last T => start t.1 = ρ) inner_keeps _ h) fun _ e => e
end Rime.BoundSessions.Wide.Patched
