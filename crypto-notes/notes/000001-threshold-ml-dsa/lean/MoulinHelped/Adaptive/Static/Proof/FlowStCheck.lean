-- Counterpart under static corruption: `MoulinHelped.Proof.FlowStCheck`.
import MoulinHelped.Adaptive.Static.Proof.FlowStBasic
import MoulinHelped.Adaptive.Static.Proof.FlowStageDefs
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {P : Plan} {t : Task G} {i : Party G}

theorem st_fly_bind {α β : Type} {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G α} (f : α → PreCommit G β) :
    (PartySteps.send s k >>= f) = .send s fun r l => k r l >>= f := rfl
theorem PartySteps.stShape_fly' {α : Type} {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G α} :
    (PartySteps.send s k).stShape = some (.inl s) := rfl
theorem PartySteps.stShape_fail' {α : Type} : (fail : PreCommit G α).stShape = none := rfl
theorem PartySteps.stShape_done' {α : Type} {a : α} : (done a : PreCommit G α).stShape = some (.inr a) := rfl
attribute [local simp] PartySteps.st_fly_after_cons PartySteps.st_done_after PartySteps.st_fail_after PartySteps.st_after_nil PartySteps.stShape_fly' PartySteps.stShape_fail' PartySteps.stShape_done'
theorem st_sentAt_c6 (m : ℕ) (l : List OpenedRelation) (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp) :
    P.sentAt t i m (.c6 l r₀ τ₂ r₁ τ₄ r₂) =
      { body := fun o => { entry := fun _ => if i ∈ t.parties then cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true)) (if i ∈ t.dealers.toFinset then cut (32, 0) (ofP (flatten (nth ![(P.fourth.folded ((P.second.folded (combined (P.eval t i o) r₀.1 l) (fun m => P.quad (P.eval t i o) (24 + 8 * m)) τ₂ r₁).cons (P.quad (P.eval t i o) (16 * P.k1 + 8)) (P.quad (P.eval t i o) (16 * P.k1 + 16))) (fun m => P.quad (P.eval t i o) (16 * P.k1 + 24 + 8 * m)) τ₄ r₂).x 0, (P.fourth.folded ((P.second.folded (combined (P.eval t i o) r₀.1 l) (fun m => P.quad (P.eval t i o) (24 + 8 * m)) τ₂ r₁).cons (P.quad (P.eval t i o) (16 * P.k1 + 8)) (P.quad (P.eval t i o) (16 * P.k1 + 16))) (fun m => P.quad (P.eval t i o) (16 * P.k1 + 24 + 8 * m)) τ₄ r₂).y 0, (P.fourth.folded ((P.second.folded (combined (P.eval t i o) r₀.1 l) (fun m => P.quad (P.eval t i o) (24 + 8 * m)) τ₂ r₁).cons (P.quad (P.eval t i o) (16 * P.k1 + 8)) (P.quad (P.eval t i o) (16 * P.k1 + 16))) (fun m => P.quad (P.eval t i o) (16 * P.k1 + 24 + 8 * m)) τ₄ r₂).z, (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))).1]))) else 0) else 0 }, echo := t.parties, lists := decide (i ∈ t.parties) } := by
  simp only [Plan.sentAt, listSent, Plan.ends, Plan.claim5, Plan.claim3, claim1, Plan.mask2, Plan.mask4, Plan.x₀, Plan.y₀, read]
  rfl
def Plan.closing (P : Plan) (t : Task G) (i : Party G) (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) : PreCommit G (PrepResult G) :=
  P.check t i l n >>= fun _ => exchange { echo := t.parties, step := .commit } >>= fun _ => pure (P.ended t out r₃)

theorem closing_after_0 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ)  :
    ((P.closing t i out r₃ l n).after ([] : List (Got G))).stShape = (P.checkStage t out r₃ l ([] : List (Got G))).map (Sum.map (P.sentAt t i (n + ([] : List (Got G)).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_done_bind, PartySteps.st_after_nil, PartySteps.stShape, Plan.checkStage]
  rfl
theorem closing_after_1 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (g₀ : Got G) :
    ((P.closing t i out r₃ l n).after ([g₀])).stShape = (P.checkStage t out r₃ l ([g₀])).map (Sum.map (P.sentAt t i (n + ([g₀]).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_done_bind, st_fitted_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil, Plan.checkStage, Task.coinOf]
  cases fit G.point t.dealers.toFinset t.f g₀.2 with
  | none => rfl
  | some c => rfl
theorem closing_after_2 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (g₀ g₁ : Got G) :
    ((P.closing t i out r₃ l n).after ([g₀, g₁])).stShape = (P.checkStage t out r₃ l ([g₀, g₁])).map (Sum.map (P.sentAt t i (n + ([g₀, g₁]).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_fitted_bind, st_require_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil, Plan.checkStage, Task.coinOf]
  cases fit G.point t.dealers.toFinset t.f g₀.2 with
  | none => rfl
  | some c₀ =>
    simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
    rfl
theorem closing_after_3 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (g₀ g₁ g₂ : Got G) :
    ((P.closing t i out r₃ l n).after ([g₀, g₁, g₂])).stShape = (P.checkStage t out r₃ l ([g₀, g₁, g₂])).map (Sum.map (P.sentAt t i (n + ([g₀, g₁, g₂]).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_fitted_bind, st_require_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil, Plan.checkStage, Task.coinOf]
  cases fit G.point t.dealers.toFinset t.f g₀.2 with
  | none => rfl
  | some c₀ =>
    simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
    cases fit G.point t.dealers.toFinset t.f g₂.2 with
    | none => rfl
    | some c₂ =>
      simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
      rfl
theorem closing_after_4 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (g₀ g₁ g₂ g₃ : Got G) :
    ((P.closing t i out r₃ l n).after ([g₀, g₁, g₂, g₃])).stShape = (P.checkStage t out r₃ l ([g₀, g₁, g₂, g₃])).map (Sum.map (P.sentAt t i (n + ([g₀, g₁, g₂, g₃]).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_fitted_bind, st_require_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil, Plan.checkStage, Task.coinOf]
  cases fit G.point t.dealers.toFinset t.f g₀.2 with
  | none => rfl
  | some c₀ =>
    simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
    cases fit G.point t.dealers.toFinset t.f g₂.2 with
    | none => rfl
    | some c₂ =>
      simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
      rfl
theorem closing_after_5 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (g₀ g₁ g₂ g₃ g₄ : Got G) :
    ((P.closing t i out r₃ l n).after ([g₀, g₁, g₂, g₃, g₄])).stShape = (P.checkStage t out r₃ l ([g₀, g₁, g₂, g₃, g₄])).map (Sum.map (P.sentAt t i (n + ([g₀, g₁, g₂, g₃, g₄]).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_fitted_bind, st_require_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil, Plan.checkStage, Task.coinOf]
  cases fit G.point t.dealers.toFinset t.f g₀.2 with
  | none => simp [st_fail_bind]
  | some c₀ =>
    simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
    cases fit G.point t.dealers.toFinset t.f g₂.2 with
    | none => simp [st_fail_bind]
    | some c₂ =>
      simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
      cases fit G.point t.dealers.toFinset t.f g₄.2 with
      | none => simp [st_fail_bind]
      | some c₄ =>
        simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
        by_cases hc : ∀ e ∈ Icc 1 P.k2, (wide (c₄ 0)).1 ≠ (e : Kp)
        · simp only [if_pos hc, Option.map_some, Sum.map_inl]
          rw [st_sentAt_c6]
          rfl
        · simp only [if_neg hc, st_fail_bind, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.stShape_fail', Option.map_none]
theorem closing_after_6 (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (g₀ g₁ g₂ g₃ g₄ g₅ : Got G) (γ : List (Got G)) :
    ((P.closing t i out r₃ l n).after (g₀ :: g₁ :: g₂ :: g₃ :: g₄ :: g₅ :: γ)).stShape = (P.checkStage t out r₃ l (g₀ :: g₁ :: g₂ :: g₃ :: g₄ :: g₅ :: γ)).map (Sum.map (P.sentAt t i (n + (g₀ :: g₁ :: g₂ :: g₃ :: g₄ :: g₅ :: γ).length)) id) := by
  simp only [Plan.closing, Plan.check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_fly_bind, st_pure_bind, st_fitted_bind, st_require_bind, PartySteps.st_fly_after_cons, PartySteps.st_after_nil, Plan.checkStage, Task.coinOf]
  cases fit G.point t.dealers.toFinset t.f g₀.2 with
  | none => rfl
  | some c₀ =>
    simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
    cases fit G.point t.dealers.toFinset t.f g₂.2 with
    | none => rfl
    | some c₂ =>
      simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
      cases fit G.point t.dealers.toFinset t.f g₄.2 with
      | none => rfl
      | some c₄ =>
        simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
        by_cases hc : ∀ e ∈ Icc 1 P.k2, (wide (c₄ 0)).1 ≠ (e : Kp)
        · simp only [if_pos hc]
          simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
          cases fit G.point t.dealers.toFinset t.f (fun j => skip (8, 16) (g₅.2 j)) with
          | none => rfl
          | some v =>
            simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
            by_cases hp : (wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1
            · cases fit G.point t.parties t.f (fun j => cut (8, 16) (g₅.2 j)) with
              | none => simp [hp, st_fail_bind]
              | some u =>
                simp only [Option.elim, Option.map_some, Option.map_none, st_pure_bind, st_fly_bind, st_fail_bind, PartySteps.st_fly_after_cons, PartySteps.st_fail_after, PartySteps.st_after_nil, PartySteps.st_bind_assoc, st_fitted_bind, st_require_bind]
                cases γ with
                | nil => simp [hp]; rfl
                | cons g γ => simp [hp]; rfl
            · simp [hp, st_fail_bind]
        · simp only [if_neg hc]; rfl
theorem closing_after (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (n : ℕ) (γ : List (Got G)) :
    ((P.closing t i out r₃ l n).after γ).stShape = (P.checkStage t out r₃ l γ).map (Sum.map (P.sentAt t i (n + γ.length)) id) := by
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩
  exacts [closing_after_0 .., closing_after_1 .., closing_after_2 .., closing_after_3 .., closing_after_4 .., closing_after_5 .., closing_after_6 ..]
end MoulinHelped.Adaptive
