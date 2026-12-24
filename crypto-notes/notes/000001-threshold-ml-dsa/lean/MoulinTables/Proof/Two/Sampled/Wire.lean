import MoulinTables.Proof.Two.Sampled.Wire.Below
import MoulinTables.Proof.Sampled.Figures

/-! # The joined bound on messages in two rounds -/
noncomputable section
namespace MoulinTables.Two.Wire.Chained
open Common Common.KeyOnly Function Classical MoulinTables.Sampled
open MoulinCores (Costs costs_iff)
open MoulinCores.Joined (Below aside_sample)
open Finset hiding image
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

def ending (key : Key) (r : (Bytes × Sig) × Book p) : P Prop :=
  accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)
theorem aside_ending (key : Key) (c : Run R ((Bytes × Sig) × Both R)) :
    (aside Table.law c >>= fun r => ending key (r.1, r.2.1.book)) = aside Table.law ((fun r => (r.1, r.2.1.book)) <$> c) >>= ending key := by
  simp only [aside, serve_map, bind_map_left]
theorem game_eq (A : Player R (Bytes × Sig)) : Wire.game C C' Q A = sample (ideal Stock.key) >>= fun key =>
    aside Table.law ((fun r => (r.1, r.2.1.book)) <$> A.serve (hostOf (Wire.move C C' Q key)) ({}, {})) >>= ending key := by
  rw [Wire.game]
  refine congrArg _ (funext fun key => Eq.trans ?_ (aside_ending key _))
  refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) rfl
  rintro (x | x) s <;> rfl
theorem shown_eq (ν) (A : KeyShown → Player R (Bytes × Sig)) : Wire.gameShown ν C C' Q A = sample (ideal Stock.key) >>= fun key =>
    sample (maskedKey key.2) >>= fun w =>
      aside Table.law ((fun r => (r.1, r.2.1.book)) <$> (A w).serve (hostOf (moveWith ν C C' Q key)) ({}, {})) >>= ending key := by
  rw [Wire.gameShown]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => Eq.trans ?_ (aside_ending key _)))
  refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g (A w) _)) (funext₂ ?_)) rfl
  rintro (x | x) s <;> rfl
theorem calls_moving (μ) {A : Player R α} {o : Bytes ⊕ Wire.Move R → Bool} (ho : ∀ x a b, o (.inr (.call x a)) = o (.inr (.call x b))) {n}
    (h : Law.Calls o A n) : Law.Calls o (Wire.moving μ A) n := by
  rw [moving_eq]
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | _ | _ | _ | ⟨x, _⟩ <;> try exact Costs.call le_rfl
  cases x with
  | hold j y =>
    cases y with
    | attempt a => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
  | _ => exact Costs.call le_rfl

theorem _root_.MoulinTables.Two.Wire.shown (h₁ : KeyRatio) : Wire.Shown := by
  refine fun p R C C' Q => ⟨fun ν μ F A under => ?_, fun key x s z => ?_⟩
  · have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (Under.one_le under))
    refine Below.pr (by positivity) ?_
    rw [shown_eq, game_eq, ← factor_eq F0, moving_eq, via_feigning]
    simp only [serve_feigning, _root_.map_bind, aside_sample, bind_assoc, ← moving_eq]
    exact below_shown h₁ fun key w => (((below C C' Q key under (A w)).serve _ _).map _).left _
  · obtain ⟨W, V⟩ := s
    cases x with
    | commit j a =>
      simp only [moveWith, Wire.move, Named.noise, exactNoise, (z a).1, (z a).2, Option.elim_some]
      rfl
    | _ => rfl
theorem _root_.MoulinTables.Two.Wire.joinedNumbers (h₁ : KeyRatio) (h₂ : Noise) (h₃ : NumbersOnMessages) : Wire.JoinedNumbers := by
  intro p R d C C' Q A h h' m ε a ok hR fit dev hC hf hQ calls
  have c : (Wire.moving (roundings p.row.n) (feigning A)).Calls h h' m :=
    ⟨calls_moving _ (fun _ _ _ => rfl) (calls_feigning fun w => (calls w).1), calls_moving _ (fun _ _ _ => rfl) (calls_feigning fun w => (calls w).2.1),
      calls_moving _ (fun _ _ _ => rfl) (calls_feigning fun w => (calls w).2.2)⟩
  have wide := devs_ge_two ok
  have under : Under p.row.n p.dev (drawn p.row.n d) (roundings p.row.n) _ := dev ▸ h₂ p.row d fit (dev ▸ wide.1) (dev ▸ wide.2)
  refine ⟨c, join_le hQ (Below.pr (by positivity) ?_) ENNReal.toReal_nonneg (h₃ p R C C' Q _ h h' m ε a ok hR hC hf hQ c)⟩
  rw [shown_eq, game_eq, ← factor_eq (Real.exp_pos _).le, moving_eq, via_feigning]
  simp only [serve_feigning, _root_.map_bind, aside_sample, bind_assoc, ← moving_eq]
  exact below_shown h₁ fun key w => (((below C C' Q key under (A w)).serve _ _).map _).left _

end MoulinTables.Two.Wire.Chained
