import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Answer
import Glaze.Game.Proof.Pool.CountsTools
import Glaze.Game.Proof.Argument.Argues.Counts
/-! # The calls of the environment and of the reduction -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed askCost claim_paid echo_paid first fold_paid follow_paid moveCost paid_zero step_paid)
end Glaze.Game.At228.Argument.Host
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Hybrid Hybrid.Count
variable {Γ : Setting} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) {a b : ℕ}

section Rules
variable {Q α β : Type} {R : Q → Type} {c : Q → ℕ}
variable (d : Desk Γ)
theorem pen_paid (p : Pen Γ α) : Paid c (d.pen p : Prog Q R _) 0 := map (serve (c := fun _ => 0) (fun
  | .inl _, _ => elim (map (draw _)) fun _ => trivial
  | .inr _, _ => trivial) (paid_zero p) _)
theorem look_paid (r B) : Paid c (d.look r B : Prog Q R _) 0 := elim (map (pen_paid ..)) fun _ => trivial
end Rules

/-! ## The environment -/
def userCost (a b : ℕ) : Ora₃ Γ ⊕ Use Γ → ℕ | .inl _ => a | .inr _ => b
theorem using_paid (i os x s) : Paid (userCost a b) (using' C i os x s) (askCost b x) := by
  cases x <;> first | trivial | exact map (draw _) | exact map (one _ le_rfl) | exact elim trivial fun _ => map (one _ le_rfl)
variable (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375)
include hN hK
theorem hosting_paid (Qa Qs Qr : ℕ) (x w) : Paid (userCost a b) (hosting g C Qa Qs Qr x w) (if x.isOracle then a else 2 ^ 5 * b) := by
  cases x with
  | oracle y => rcases y with y | y | y; exacts [trivial, trivial, map (one _ le_rfl)]
  | corrupt i => trivial
  | ideal c x => rw [hosting]; split; exacts [map (draw _), trivial]
  | step i run x =>
    rw [hosting]; split
    · split
      · trivial
      · exact map (serve (using_paid C i _) (step_paid g hN hK ..) _)
    · trivial
theorem around_calls {n : Numbers} {A} (cnt : Counted₃ n A) (Qa Qs Qr : ℕ) :
    Law.Calls Sum.isLeft (around g C Qa Qs Qr A) n.q ∧ Law.Calls Sum.isRight (around g C Qa Qs Qr A) (2 ^ 5 * n.qM) := by
  have h (a b : ℕ) : Paid (userCost a b) (around g C Qa Qs Qr A) (a * n.q + 2 ^ 5 * b * n.qM) :=
    free (draw _) fun _ => map (serve (hosting_paid g C hN hK _ _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := userCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp)),
    calls (c := userCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp))⟩
omit hN hK

/-! ## The reduction -/
theorem after_paid (i) (s : State₂ Γ) (d x y) : Paid (moveCost a b) (after i s d x y) a := by
  cases x <;> cases y <;> first | trivial | skip
  · exact map ((map (pen_paid ..)).mono (Nat.zero_le _))
  · exact Count.rest (claim_paid ..) fun _ => elim trivial fun _ => elim trivial fun _ => pen_paid ..
include hN in
theorem before_paid (i) (s : State₂ Γ) (os d x) : Paid (moveCost a b) (before i s os d x) (20 * (a + b)) := by
  have fold {β : Type} {f : β → Party Γ.ρ → OnBoard Γ β} (h : ∀ s x, Paid (moveCost a b) (f s x) (a + b)) (s) :=
    (fold_paid h (List.finRange Γ.ρ.N) s).mono (Nat.mul_le_mul_right _ (List.length_finRange.trans_le hN))
  cases x with
  | pool2 id lines =>
    refine map (elim trivial fun p => ?_)
    split
    · refine fold (fun _ _ => ?_) _
      split
      · exact free (look_paid ..) fun _ => Count.rest (one _ (Nat.le_add_left ..)) fun _ => trivial
      · trivial
    · trivial
  | answer id j r =>
    rw [before_answer]
    refine map (fold (fun _ _ => ?_) _)
    unfold body; split
    · refine seq a b le_rfl (claim_paid ..) fun _ => ?_
      split
      · refine free (pen_paid ..) fun _ => ?_
        dsimp only; split
        · exact Count.rest (one _ le_rfl) fun _ => trivial
        · trivial
      · trivial
    · trivial
  | _ => trivial
include hN hK
theorem extractor_paid (Qa Qs Qr : ℕ) (k x u) :
    Paid (moveCost a b) (extractor C Qa Qs Qr k x u) (if x.isOracle then a else 2 ^ 16 * a + 2 ^ 5 * b) := by
  have led (i run x l r y) : Paid (moveCost a b) ((control (Γ := Γ) k i run x l).via (echo r y)) (55523 * a) :=
    via (echo_paid r y) (controlled hN hK ..)
  obtain ⟨w, st, d⟩ := u
  cases x with
  | oracle y => rcases y with y | y | y; exacts [map (one _ le_rfl), map (one _ le_rfl), map ((pen_paid ..).mono (Nat.zero_le _))]
  | corrupt i => trivial
  | ideal c x => exact map (one _ (by simp [moveCost, Move.isOracle]; omega))
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · refine seq b (55523 * a) (by simp [Move.isOracle]; omega) (one _ le_rfl) fun _ => ?_
      split; exacts [Count.rest (led ..) fun _ => trivial, trivial]
    · rw [extractor_step]; split
      · exact seq _ (b + (55523 * a + (3 * a + a))) (by simp [Move.isOracle]; omega) (before_paid hN ..) fun _ =>
          seq _ _ le_rfl (one _ le_rfl) fun _ => seq _ _ le_rfl (elim trivial fun _ => map (led ..)) fun _ =>
          seq _ _ le_rfl (follow_paid ..) fun _ => Count.rest (after_paid ..) fun _ => trivial
      · trivial
theorem extracting_counts {n : Numbers} {A} (cnt : Counted₃ n A) (Qa Qs Qr : ℕ) : Counted₂ n.extracted (extracting C Qa Qs Qr A) := fun x => by
  have h (a b : ℕ) : Paid (moveCost a b) (extracting C Qa Qs Qr A x) (a * n.q + (2 ^ 16 * a + 2 ^ 5 * b) * n.qM) :=
    map (serve (extractor_paid C hN hK _ _ _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := moveCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp [Numbers.extracted])),
    calls (c := moveCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp [Numbers.extracted]))⟩

end Glaze.Game.At228.Argument.Host
