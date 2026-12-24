import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTop
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Wide.Keep
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T} {ρ : Key × Mat}
abbrev start (s : Box' T) : Key × Mat := (s.rho₀, s.A₀)
theorem act_keeps (h : start s = ρ) (x : Still.Keygen.Op T) : Gives (fun r => start r.2 = ρ) (act C' ld 13 s x) := by
  cases x
  case deal m x =>
    have hp : start { s with past := m :: s.past } = ρ := h
    unfold act
    refine gives_must fun _ => ?_
    dsimp only
    split_ifs
    all_goals
      cases x
      all_goals dsimp only
      all_goals first
        | exact gives_map fun _ => h | exact gives_map fun _ => hp
        | exact gives_bind (P := fun a => start a = ρ) (gives_pure h) fun a u => gives_map fun _ => u
        | exact gives_bind (P := fun a => start a = ρ) (gives_pure hp) fun a u => gives_map fun _ => u
        | split_ifs
          · first
            | exact gives_bind (P := fun a => start a = ρ) (gives_map fun _ => h) fun a u => gives_map fun _ => u
            | exact gives_bind (P := fun a => start a = ρ) (gives_map fun _ => hp) fun a u => gives_map fun _ => u
          · first | exact gives_map fun _ => h | exact gives_map fun _ => hp
            | exact gives_bind (P := fun a => start a = ρ) (gives_pure h) fun a u => gives_map fun _ => u
            | exact gives_bind (P := fun a => start a = ρ) (gives_pure hp) fun a u => gives_map fun _ => u
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact h
theorem answer_keeps (h : start s = ρ) (x : Still.Keygen.Op T) : Leaves (fun r => start r.2 = ρ) (Still.Keygen.answer C' ld 13 x s) := by
  have r (x : Still.Keygen.Op T) : Leaves (fun r => start r.2 = ρ) (Still.Keygen.refuse C' ld 13 s x) := by
    unfold Still.Keygen.refuse; split_ifs
    · exact h
    · exact leaves_bind (act_keeps (C' := C') h x) fun | some a, u => u a rfl | none, _ => h
  cases x
  case pub => exact leaves_map _ fun _ => h
  all_goals exact r _
theorem finish_keeps (x : Still.Keygen.Op T) (s : Last T) (h : start s.1 = ρ) : Leaves (start ·.2.1 = ρ) (finish C' ld x s) := by
  cases x <;> simp only [finish]
  case showSi l =>
    split
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => h
    · exact h
  all_goals first
    | exact leaves_bind (leaves_via (answer_keeps h _)) fun _ e => e
    | exact leaves_map _ fun _ => h
variable {r : ℕ}
theorem host_a (rho : Key) (s : (toDealt T C' ld r).σ) : (toDealt T C' ld r).host (.ora (.a rho)) s =
    if rho = s.2.1.rho₀ then .ret (s.2.1.A₀, s) else .ask (.inr (.inr (.inl (.a rho)))) fun A => .ret (A, s) := by
  have e : (toDealt T C' ld r).host (.ora (.a rho)) s = (·, s) <$> right (side (ask ld 13 (s.2.1.data.box T) (.a rho))) := by
    show _ <$> (right ((·, s.2) <$> answerOf ld s.2.1.data (.a rho)) >>= fun x => pure ((x.1, s.1), x.2)) = _
    rw [Shape.right_map]; simp only [bind_map_left]; exact _root_.map_bind ..
  by_cases h : rho = s.2.1.rho₀
  · have a : ask ld 13 (s.2.1.data.box T) (.a rho) = pure s.2.1.A₀ := if_pos ⟨by decide, h⟩
    exact (e.trans (congrArg (fun p => (·, s) <$> right (side p)) a)).trans (if_pos h).symm
  · have a : ask ld 13 (s.2.1.data.box T) (.a rho) = base (.a rho) := if_neg fun e => h e.2
    exact (e.trans (congrArg (fun p => (·, s) <$> right (side p)) a)).trans (if_neg h).symm
end Rime.Estimates.Repair.Wide.Keep
