import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Calm
import Glaze.Game.Proof.Argument.Argues.Shapes
/-! # The step Prove, written out -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Proving Spent inner_pure staged stepAt step_eq)
end Glaze.Game.At228.Argument.Host
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {G : Ghost Γ} {id : B32} {run : ℕ}

/-! ## Prove -/
theorem prove_cases (h : Sound i k s G) (b n os) : (∃ x p ct c, Proving i s id b n os x p ct c) ∨
    ∃ s', stepAt g i run (.inr (.prove id b n os)) s = pure (.inner .refused, s') ∧
      Plain g k i run (.inr (.prove id b n os)) s G (.refused, s') := by
  have still (e : control s.1.1 i run (.inr (.prove id b n os)) s.1.2.1 = pure (.refused, s.1.2.1)) :
      stepAt g i run (.inr (.prove id b n os)) s = pure (.inner .refused, s) ∧ _ := ⟨by simp [step_eq, inner_pure e], plain_still (g := g) h e⟩
  cases e : s.1.2.1.pools id with
  | none => exact .inr ⟨s, still (by simp only [control, e])⟩
  | some x =>
    cases st : x.stage b <;> try (refine .inr ⟨s, still ?_⟩; simp only [control, e, st]; done)
    rename_i ct picks o
    have used (q : control s.1.1 i run (.inr (.prove id b n os)) s.1.2.1 = pure (.refused, s.1.2.1.staged id x b .used)) :
        stepAt g i run (.inr (.prove id b n os)) s = pure (.inner .refused, staged s id x b .used s.1.2.2) ∧
        Plain g k i run (.inr (.prove id b n os)) s G (.refused, staged s id x b .used s.1.2.2) :=
      ⟨by simp only [step_eq, inner_pure q, map_pure, if_true]; rfl, h.staged e (Grows.refl none G).toRises rfl (.inl (by simp [st])) nofun
        (.inl ⟨by simp [st, Spent], rfl⟩), fun t ht => by rw [ht.ledgerAt, ← h.key, q]; exact ht.staged e nofun⟩
    cases pk : picks n with
    | none => exact .inr ⟨_, used (by simp only [control, e, st, pk])⟩
    | some c =>
      by_cases m : os i = o n ∧ Γ.ρ.InWindow (∑ j ∈ x.set, os j)
      · obtain ⟨p, e₁, -⟩ := h.held id x e
        exact .inl ⟨x, p, ct, c, e, e₁, ⟨picks, o, st, pk, m.1⟩, fun _ _ => by simp only [control, e, st, pk, if_pos m]; rw [m.1]⟩
      · exact .inr ⟨_, used (by simp only [control, e, st, pk, if_neg m])⟩

end Glaze.Game.At228.Argument.Host
