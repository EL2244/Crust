import MoulinMajority.Adaptive.Witness.Tie.Program
/-! # The plain engine of the copy -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {β β' : Type} (t : MoulinMajority.Task (G.static C)) (P : MoulinMajority.Plan) (i : Party G)

theorem up_assign : ∀ (c : List (MoulinMajority.Relation Affine)) (n), assign (c.map (·.up)) n = MoulinMajority.assign c n
  | [], _ => rfl
  | x :: l, n => by simp only [List.map_cons, assign, MoulinMajority.assign, up_assign l]; rfl
theorem up_openings (f : β → β') : ∀ (p : MoulinMajority.Program Affine β) n seen k (x : MoulinMajority.PartyState (G.static C) → MoulinMajority.Message (G.static C)),
    upPre (fun y => (f y.1, y.2)) (P.openings t i p n seen k x) = P.up.openings t.up i (p.up f) n seen k fun o => (x (o.down C)).up
  | .done _, _, _, _, _ => rfl
  | .fail, _, _, _, _ => rfl
  | .step c e, n, seen, k, x => by
    simp only [MoulinMajority.Plan.openings, MoulinMajority.Program.up, Plan.openings, up_assign, List.zipWith_map_left, up_padded, up_eval,
      MoulinMajority.PartySteps.up]
    congr 1
    funext r l
    exact up_openings f _ _ _ _ _
theorem up_openCoin {x x'} (h : ∀ o, x (PartyState.down C o) = x' o) : upPre id (MoulinMajority.openCoin t i x) = openCoin t.up i x' := by
  unfold MoulinMajority.openCoin openCoin
  exact steps_then (steps_listing i (by simp) rfl h rfl) fun _ => steps_then (steps_fitted (by simp) (by simp) rfl) fun _ => rfl
theorem up_foldRound (n R) {x x'} (h : ∀ o, x (PartyState.down C o) = x' o) : upPre id (MoulinMajority.foldRound t i n R x) = foldRound t.up i n R x' := by
  unfold MoulinMajority.foldRound foldRound
  refine steps_then (steps_exchange ?_) fun _ => rfl
  simp only [MoulinMajority.Outgoing.up, up_padded, ← h]; rfl
theorem up_check (l n) : upPre id (P.check t i l n) = P.up.check t.up i l n := by
  unfold MoulinMajority.Plan.check Plan.check
  simp only [up_eval, up_points, up_dealers, up_parties, up_f, up_count, up_k1, up_k2]
  refine steps_then (up_openCoin t i fun _ => rfl) fun r₀ => steps_then (up_foldRound t i _ _ fun _ => rfl) fun τ₂ =>
    steps_then (up_openCoin t i fun _ => rfl) fun r₁ => steps_then (up_foldRound t i _ _ fun _ => rfl) fun τ₄ =>
    steps_then (up_openCoin t i fun _ => rfl) fun r₂ => steps_then (steps_require .rfl) fun _ =>
    steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun l => steps_then (steps_fitted rfl rfl rfl) fun v =>
    steps_then (steps_require .rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ => rfl
theorem up_engine : upPre (·.up) (P.engine t i) = P.up.engine t.up i := by
  unfold MoulinMajority.Plan.engine Plan.engine
  simp only [up_eval, up_points, up_parties, up_attempts, up_padded, up_roundingMessage]
  refine steps_then (steps_exchange rfl) fun r => steps_then (steps_require .rfl) fun _ =>
    steps_then ((up_openings t P i (·.up) _ _ _ _ _).trans ?_) fun y => steps_then (up_check t P i _ _) fun _ =>
    steps_then (steps_exchange rfl) fun _ => steps_pure ?_
  · simp only [up_candidateOf, up_audit, apply_ite MoulinMajority.Message.up]; rfl
  · simp only [MoulinMajority.PrepResult.up, up_candidateOf]
    congr 1; funext j o x k; cases x <;> rfl
end MoulinMajority.Adaptive
