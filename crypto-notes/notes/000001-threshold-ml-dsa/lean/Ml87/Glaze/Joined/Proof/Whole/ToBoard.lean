import Ml87.Glaze.Joined.Statement.Dealt
import Ml87.Glaze.Joined.Proof.Names.Main
import Ml87.Glaze.Joined.Proof.Names.Seeds
import Ml87.Glaze.Joined.Proof.Whole.Tame
-- A copy of `Glaze.Joined.Proof.Whole.ToBoard` at the constants of ML-DSA-87.
/-! # From the protocol with seeds and names to the board -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical
open Finset hiding image
variable {Γ : Setting} {S : Session Γ}

theorem plain_events {γ : Type} (w : Log (scheme₃ Γ S)) (F : Event (scheme₂ Γ realTest S) → Option γ) (G : Event (scheme₃ Γ S) → Option γ)
    (h : ∀ i n x o l, F (.step i n (x.map id (·.1)) o.1 l) = G (.step i n x o l)) (h' : ∀ i, F (.corrupt i) = G (.corrupt i)) :
    (plainLog w).events.filterMap F = w.events.filterMap G := by
  simp only [plainLog, List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun | .step .. => h .. | .corrupt _ => h' _)
theorem same_model (Qa Qs : ℕ) : (argued Γ S).model Qa Qs = model₃ Γ S Qa Qs := by
  refine congrArg (fun a => ({ Model.static fun c => c.T - 1 with allows := a } : Model (scheme₃ Γ S))) ?_
  funext w i run x
  rcases x with t | ⟨x, os⟩
  · rfl
  cases x
  case list id T B =>
    refine Eq.trans ?_ (congrArg (fun l : List (Sid × Order Γ) => ∑ p ∈ insert (id, B) l.toFinset, p.2.size ≤ Qa ∧ ∀ p ∈ l, p.2.sn = B.sn → p.2.file = B.file)
      (plain_events w _ _ (fun _ _ x _ _ => ?_) fun _ => rfl : _ = Below.joins (P := argued Γ S) w)).symm
    · simp only [Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, and_true]; rfl
    · rcases x with _ | ⟨x, _⟩; rfl; cases x <;> rfl
  case answer id b ls m =>
    refine Eq.trans ?_ (congrArg (fun l : List (Sid × ℕ) => #(insert (id, b) l.toFinset) ≤ Qs)
      (plain_events w _ _ (fun _ _ x o _ => ?_) fun _ => rfl : _ = Below.answers (P := argued Γ S) w)).symm
    · simp only [Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, true_and, Below.answers]
      congr!
    · rcases x with _ | ⟨x, _⟩; rfl
      obtain ⟨o, _⟩ := o
      by_cases r : ∃ z, o = .inner (.response z)
      · refine Eq.trans ?_ (if_pos r).symm
        obtain ⟨z, rfl⟩ := r
        cases x <;> rfl
      · refine Eq.trans ?_ (if_neg r).symm
        cases x <;> try rfl
        rcases o with u | _ | _ | _ | _ <;> try rfl
        cases u <;> first | rfl | exact (r ⟨_, rfl⟩).elim
  all_goals exact eq_true ⟨nofun, nofun⟩
theorem sameCaps : SameCaps := fun Γ S n C A => by
  have e : (argued Γ S).world.env = (world₃ Γ).env :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  exact (congrArg (fun M : Model (scheme₃ Γ S) => M.adv (argued Γ S).world.env C (M.unapproved 0) A) (same_model n.Qa n.Qs)).trans
    (congrArg (fun E => (model₃ Γ S n.Qa n.Qs).adv E C ((model₃ Γ S n.Qa n.Qs).unapproved 0) A) e)
theorem toBoard_of (h : Argues) : ToBoard := by
  intro Γ S oneKey d n C A on sound near early one few c
  have sum (a b c d : ℝ) : a + b + c + d = a + (d + c + b) := by ring
  obtain ⟨a₁, c₁⟩ := seeds Γ _ _ _ (begins Γ S) oneKey d (model₇ (argued Γ S) n.Qa n.Qs) (.random (laws₇ (argued Γ S))) C n A on.1 sound few c
  obtain ⟨a₂, c₂⟩ := names Γ (argued Γ S) C n _ c₁
  rw [sameCaps] at a₂
  obtain ⟨a₃, c₃⟩ := h Γ S C n.unnamed _ on sound (nearHaarTamed _ near) early one c₂
  exact ⟨(a₁.trans (add_le_add_left (a₂.trans (add_le_add_left a₃ _)) _)).trans_eq (sum ..), c₃⟩

end Glaze.Game.Joined
