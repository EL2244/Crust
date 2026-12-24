import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Answer
import Ml87.Glaze.Centred.Game.Proof.Pool.CountsTools
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Counts` at the constants of ML-DSA-87.
/-! # The calls of the environment and of the reduction -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Hybrid Hybrid.Count
variable {Γ : Setting} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) {a b : ℕ}

section Rules
variable {Q α β : Type} {R : Q → Type} {c : Q → ℕ}
theorem Quiet.paid {P : α → Prop} {p : Prog Q R α} (h : Quiet P p) (n : ℕ) : Paid c p n := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact fun y hy => ih y (h y hy)
  | ask x k ih => exact h.elim
theorem paid_zero (p : Prog Q R α) : Paid (fun _ => 0) p 0 := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact fun y _ => ih y
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem fold_paid {f : β → α → Prog Q R β} (h : ∀ s x, Paid c (f s x) a) (l : List α) (s : β) : Paid c (l.foldlM f s) (l.length * a) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact seq a _ (by simp [add_mul, add_comm]) (h s x) ih
variable (d : Desk Γ)
theorem pen_paid (p : Pen Γ α) : Paid c (d.pen p : Prog Q R _) 0 := map (serve (c := fun _ => 0) (fun
  | .inl _, _ => elim (map (draw _)) fun _ => trivial
  | .inr _, _ => trivial) (paid_zero p) _)
theorem look_paid (r B) : Paid c (d.look r B : Prog Q R _) 0 := elim (map (pen_paid ..)) fun _ => trivial
end Rules

/-! ## The environment -/
def userCost (a b : ℕ) : Ora₃ Γ ⊕ Use Γ → ℕ | .inl _ => a | .inr _ => b
def askCost (b : ℕ) : Ask₂ Γ → ℕ | .take .. => 0 | _ => b
theorem using_paid (i os x s) : Paid (userCost a b) (using' C i os x s) (askCost b x) := by
  cases x <;> first | trivial | exact map (draw _) | exact map (one _ le_rfl) | exact elim trivial fun _ => map (one _ le_rfl)
theorem op_paid (k i pair sent x u) : Paid (askCost b) (opAt g k i pair sent x u) (Count.weight 0 0 0 b b x) := by
  cases x with
  | hash | ora | «open» => trivial
  | join id S B =>
    rw [op_join]
    refine free (one _ le_rfl) fun _ => elim trivial fun _ => free (draw _) fun _ => ?_
    split
    · exact Count.rest (one _ le_rfl) fun _ => free (draw _) fun _ => free (draw _) fun _ => trivial
    · trivial
  | tag id => rw [op_tag]; trivial
  | commit id S B n => exact (op_commit g k i pair sent id u S B n).paid _
  | score id S B n c => exact (op_score g k i pair sent id u S B n c).paid _
  | prove => rw [op_prove]; exact elim trivial fun _ => map (one _ le_rfl)
  | check id y => obtain ⟨n, l, ct, c, o⟩ := y; rw [op_check]; exact map (elim trivial fun _ => elim trivial fun _ => one _ le_rfl)
  | respond id S n ct c os => obtain ⟨z, hz⟩ := op_respond g k i pair id u S n ct c os; rw [hz]; trivial
variable (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388)
include hN hK
theorem step_paid (i run x s) : Paid (askCost b) (stepAt g i run x s) (2 ^ 5 * b) := by
  have inner (sent x s) : Paid (askCost b) (innerAt g i sent run x s) (2 ^ 5 * b) :=
    map ((serve (op_paid g _ i _ sent) (controlled hN hK ..) _).mono (by omega))
  have pool (id x n) (h : ∀ (p : Round Γ) tr pair, Paid (Sum.elim (fun _ => 0) (askCost b)) (p.next tr pair i x) n) :
      Paid (askCost b) (poolAt g i id x s) n :=
    elim trivial fun _ => map (via (fun | .inl _ => trivial | .inr _ => one _ le_rfl) (h ..))
  have none (id x) (h : ∀ id y, x ≠ .pool2 id y) : Paid (askCost b) (poolAt g i id x s) 0 := pool id x 0 fun p tr pair => by
    cases x <;> simp only [Round.next] <;> repeat' first
      | exact (h _ _ rfl).elim | trivial | exact one _ le_rfl | exact draw _ | split | refine free ?_ fun _ => ?_
      | refine members_free fun _ => ?_ | refine loop_free fun _ => ?_
  rw [step_eq]
  rcases x with t | x
  · exact map (inner ..)
  cases x with
  | pool2 id x =>
    refine pool _ _ _ fun p tr pair => ?_
    simp only [Round.next]; split
    · exact Count.rest (members hN b (by omega) fun _ => one _ le_rfl) fun _ => trivial
    · trivial
  | pool3 id x | pool4 id x | pool5 id x | pool6 id x => exact (none _ _ (by nofun)).mono (Nat.zero_le _)
  | pool7 id x => exact free (none _ _ nofun) fun _ => map (inner ..)
  | _ => exact map (inner ..)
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
def moveCost (a b : ℕ) : Move (scheme₂ Γ) → ℕ | .oracle _ => a | _ => b
theorem echo_paid (r : Rounds Γ) (y x) : Paid (moveCost a b) (echo r y x) (Count.weight a a 0 0 0 x) := by
  cases x with
  | hash => exact one _ le_rfl
  | ora z => cases z <;> exact one _ le_rfl
  | _ => trivial
theorem follow_paid (k) (r : Rounds Γ) (x y) : Paid (moveCost a b) (follow k r x y) (3 * a) := by
  cases x <;> cases y <;> first | trivial | skip
  exact elim trivial fun _ => seq a (2 * a) (by omega) (one _ le_rfl) fun _ => seq a a (by omega) (one _ le_rfl) fun _ =>
    Count.rest (one _ le_rfl) fun _ => trivial
theorem claim_paid (s : State₂ Γ) (id j l ℓ) : Paid (moveCost a b) (claimOf s id j l ℓ) a := by
  unfold claimOf; split; exacts [map (one _ le_rfl), trivial]
theorem after_paid (i) (s : State₂ Γ) (d x y) : Paid (moveCost a b) (after i s d x y) a := by
  cases x <;> cases y <;> first | trivial | skip
  · exact map ((map (pen_paid ..)).mono (Nat.zero_le _))
  · exact Count.rest (claim_paid ..) fun _ => elim trivial fun _ => elim trivial fun _ => pen_paid ..
include hN in
theorem before_paid (i) (s : State₂ Γ) (os d x) : Paid (moveCost a b) (before i s os d x) (25 * (a + b)) := by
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
  have led (i run x l r y) : Paid (moveCost a b) ((control (Γ := Γ) k i run x l).via (echo r y)) (59391 * a) :=
    via (echo_paid r y) (controlled hN hK ..)
  obtain ⟨w, st, d⟩ := u
  cases x with
  | oracle y => rcases y with y | y | y; exacts [map (one _ le_rfl), map (one _ le_rfl), map ((pen_paid ..).mono (Nat.zero_le _))]
  | corrupt i => trivial
  | ideal c x => exact map (one _ (by simp [moveCost, Move.isOracle]; omega))
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · refine seq b (59391 * a) (by simp [Move.isOracle]; omega) (one _ le_rfl) fun _ => ?_
      split; exacts [Count.rest (led ..) fun _ => trivial, trivial]
    · rw [extractor_step]; split
      · exact seq _ (b + (59391 * a + (3 * a + a))) (by simp [Move.isOracle]; omega) (before_paid hN ..) fun _ =>
          seq _ _ le_rfl (one _ le_rfl) fun _ => seq _ _ le_rfl (elim trivial fun _ => map (led ..)) fun _ =>
          seq _ _ le_rfl (follow_paid ..) fun _ => Count.rest (after_paid ..) fun _ => trivial
      · trivial
theorem extracting_counts {n : Numbers} {A} (cnt : Counted₃ n A) (Qa Qs Qr : ℕ) : Counted₂ n.extracted (extracting C Qa Qs Qr A) := fun x => by
  have h (a b : ℕ) : Paid (moveCost a b) (extracting C Qa Qs Qr A x) (a * n.q + (2 ^ 16 * a + 2 ^ 5 * b) * n.qM) :=
    map (serve (extractor_paid C hN hK _ _ _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := moveCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp [Numbers.extracted])),
    calls (c := moveCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp [Numbers.extracted]))⟩

end Glaze.Game.Argument.Host
