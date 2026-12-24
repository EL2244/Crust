import Ml87.Glaze.Groups.Proof.Argument.Argues.Ops
import Ml87.Glaze.Groups.Proof.Pool.CountsTools
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Counts` for keys on small groups.
/-! # The calls of the environment and of the reduction -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Argument.Host Hybrid Hybrid.Count
open Glaze.Game.Hybrid (Paid)
open Glaze.Game.Hybrid.Count (calls)
variable {Γ : Setting} {S : Session Γ} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) {a b : ℕ}

section Rules
variable {Q α β : Type} {R : Q → Type} {c : Q → ℕ}
theorem quiet_paid {P : α → Prop} {p : Prog Q R α} (h : Quiet P p) (n : ℕ) : Paid c p n := by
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
end Rules

/-! ## The environment -/
def userCost (a b : ℕ) : Ora₃ Γ ⊕ Use Γ → ℕ | .inl _ => a | .inr _ => b
def askCost (b : ℕ) : Ask₂ Γ → ℕ | .inl _ => 0 | .inr _ => b
theorem using_paid (i os x) (s : Mid S) : Paid (userCost a b) (using' C i os x s) (askCost b x) := by
  rcases x with x | x
  · exact map (draw _)
  cases x <;> first | trivial | exact map (one _ le_rfl) | exact elim trivial fun _ => map (one _ le_rfl)
theorem op_paid (k i pair marked x u) : Paid (askCost b) (opAt g k i pair marked x u) (Count.weight 0 0 0 b b x) := by
  cases x with
  | hash | ora | «open» => trivial
  | join id T B =>
    rw [op_join]
    refine free (one _ le_rfl) fun _ => elim trivial fun _ => free (draw _) fun _ => ?_
    repeat' first | trivial | exact Count.rest (one _ le_rfl) fun _ => free (draw _) fun _ => trivial | refine free (draw _) fun _ => ?_ | split
  | tag id => rw [op_tag]; trivial
  | commit id T B n => exact quiet_paid (op_commit g k i pair marked id u T B n) _
  | score id T B n c => exact quiet_paid (op_score g k i pair marked id u T B n c) _
  | prove id n ct x o =>
    rcases e : u.2 id with _ | p
    · simp only [opAt, operate, ask, serve_seq, serve_map, serve_call, adapt_link, pure_bind, adapt_prove, e, Option.elim_none]; trivial
    · rw [op_prove g k i pair marked id u n ct x o p e]; exact map (one _ le_rfl)
  | link => rw [op_link]; trivial
  | check id y => rw [op_check]; exact map (elim trivial fun _ => by split; exacts [trivial, one _ le_rfl])
  | respond id T n ct label c os ls => obtain ⟨z, hz⟩ := op_respond g k i pair id u T n ct label c os ls; rw [hz]; trivial
section
variable (row : Γ.OnLines)
include row
theorem step_paid (i run x s) : Paid (askCost b) (stepAt g i run x s) (2 ^ 5 * b) := by
  have hN := N_le row
  have inner (marked x s) : Paid (askCost b) (innerAt g i marked run x s) (26 * b) := map ((serve (op_paid g _ i _ marked) (controlled row ..) _).mono (by omega))
  have pool (id x n) (h : ∀ (p : Round Γ) tr, Paid (Sum.elim (fun _ => 0) (askCost b)) (p.next tr i x) n) : Paid (askCost b) (poolAt g i id x s) n :=
    elim trivial fun _ => map (via (fun | .inl _ => trivial | .inr _ => one _ le_rfl) (h ..))
  rw [step_eq]
  rcases x with t | x
  · exact map ((inner ..).mono (by omega))
  cases x with
  | list id T B => dsimp only; split; exacts [trivial, map ((inner ..).mono (by omega))]
  | toss id x =>
    refine pool _ _ _ fun p tr => ?_
    simp only [Round.next]; split
    · exact Count.rest (members hN b (by omega) fun _ => one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => trivial
    · trivial
  | link id x =>
    refine pool _ _ _ fun p tr => ?_
    simp only [Round.next]
    refine free (members hN 0 le_rfl fun _ => one _ le_rfl) fun _ => ?_
    split
    · refine free (one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => Count.rest (one _ (by show b ≤ _; omega)) fun _ => ?_
      split; exacts [free (one _ le_rfl) fun _ => trivial, trivial]
    · trivial
  | check id x y z =>
    refine pool _ _ _ fun p tr => ?_
    simp only [Round.next]; split
    · refine Count.rest (members hN b (by omega) fun _ => ?_) fun _ => ?_ <;> split
      exacts [trivial, free (one _ le_rfl) fun _ => one _ le_rfl, free (one _ le_rfl) fun _ => trivial, trivial]
    · trivial
  | ready id =>
    refine free (pool _ _ _ fun p tr => ?_) fun _ => map ((inner ..).mono (by omega))
    simp only [Round.next]; split; exacts [map (one _ le_rfl), trivial]
  | _ => exact map ((inner ..).mono (by omega))
theorem hosting_paid (Qa Qs : ℕ) (x) (w : Play S) : Paid (userCost a b) (hosting g C Qa Qs x w) (if x.isOracle then a else 2 ^ 5 * b) := by
  cases x with
  | oracle y => rcases y with y | y | y; exacts [trivial, trivial, map (one _ le_rfl)]
  | corrupt i => trivial
  | ideal c x => rw [hosting]; split; exacts [map (draw _), trivial]
  | step i run x => rw [hosting]; split; exacts [map (serve (using_paid C i _) (step_paid g row ..) _), trivial]
theorem around_calls {n : Numbers} {A : Adversary (scheme₃ Γ S) (Forgery (types Γ))} (cnt : Counted₃ n A) (Qa Qs : ℕ) :
    Law.Calls Sum.isLeft (around g C Qa Qs A) n.q ∧ Law.Calls Sum.isRight (around g C Qa Qs A) (2 ^ 5 * n.qM) := by
  have h (a b : ℕ) : Paid (userCost a b) (around g C Qa Qs A) (a * n.q + 2 ^ 5 * b * n.qM) :=
    free (draw _) fun _ => map (serve (hosting_paid g C row _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := userCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp)),
    calls (c := userCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp))⟩
end

/-! ## The reduction -/
def moveCost (a b : ℕ) : Move (scheme₂ Γ realTest S) → ℕ | .oracle _ => a | _ => b
theorem echo_paid (r : Rounds Γ) (y x) : Paid (moveCost (S := S) a b) (echo r y x) (Count.weight a a 0 0 0 x) := by
  cases x with
  | hash => exact one _ le_rfl
  | ora z => cases z <;> exact one _ le_rfl
  | _ => trivial
theorem follow_paid (k) (r : Rounds Γ) (x y) : Paid (moveCost (S := S) a b) (follow k r x y) (3 * a) := by
  cases x <;> cases y <;> first | trivial | skip
  · exact elim trivial fun _ => seq a (2 * a) (by omega) (one _ le_rfl) fun _ => seq a a (by omega) (one _ le_rfl) fun _ => Count.rest (one _ le_rfl) fun _ => trivial
  · next y => cases y <;> trivial
theorem claim_paid (p : Round Γ) (x) : Paid (moveCost (S := S) a b) (p.claim onPool x) (3 * a) :=
  seq a (2 * a) (by omega) (one _ le_rfl) fun _ => seq a a (by omega) (one _ le_rfl) fun _ => Count.rest (one _ le_rfl) fun _ => trivial
theorem after_paid (i) (s : State₂ Γ) (d x y) : Paid (moveCost (S := S) a b) (afterStep i s d x y) (3 * a) := by
  cases x <;> cases y <;> first | trivial | skip
  · exact map ((map (pen_paid ..)).mono (Nat.zero_le _))
  · exact elim trivial fun _ => Count.rest (one _ (by show a ≤ _; omega)) fun _ => map (elim trivial fun _ => pen_paid ..)
  · rw [afterStep]; split
    · exact Count.rest (claim_paid ..) fun _ => map (elim trivial fun _ => pen_paid ..)
    · trivial
variable (row : Γ.OnLines)
include row
theorem before_paid (i) (s : State₂ Γ) (os d x) : Paid (moveCost (S := S) a b) (beforeStep i s os d x) (25 * (3 * a + b)) := by
  have fold {β : Type} {f : β → Party Γ.ρ → OnBoard S β} (h : ∀ s x, Paid (moveCost a b) (f s x) (3 * a + b)) (s) :=
    (fold_paid h (List.finRange Γ.ρ.N) s).mono (Nat.mul_le_mul_right _ (List.length_finRange.trans_le (N_le row)))
  have mark {T marked f} (h : ∀ l d, Paid (moveCost a b) (f l d) (3 * a + b)) (d) : Paid (moveCost a b) (marking (S := S) T marked f d) (25 * (3 * a + b)) :=
    fold (fun _ _ => by dsimp only; split; exacts [map (h ..), trivial]) _
  have tell (x) : Paid (moveCost a b) (onBoard (S := S) x) b := map (one _ le_rfl)
  cases x with
  | toss id lines =>
    refine map (elim trivial fun p => ?_)
    split
    · refine fold (fun _ _ => ?_) _
      split
      · exact free (map (pen_paid ..)) fun _ => Count.rest ((tell _).mono (Nat.le_add_left ..)) fun _ => trivial
      · trivial
    · trivial
  | check id links ties marked =>
    refine map (elim trivial fun p => ?_)
    split
    · refine mark (fun _ _ => seq a b (by omega) (one _ le_rfl) fun _ => ?_) _
      split
      · refine free (pen_paid ..) fun _ => ?_
        dsimp only; split
        exacts [Count.rest (tell _) fun _ => trivial, trivial]
      · trivial
    · trivial
  | answer id j ls marked =>
    rw [beforeStep]
    refine map ?_
    split
    · refine mark (fun _ _ => seq (3 * a) b le_rfl (claim_paid ..) fun _ => ?_) _
      split
      · refine free (pen_paid ..) fun _ => ?_
        dsimp only; split
        exacts [Count.rest (tell _) fun _ => trivial, trivial]
      · trivial
    · trivial
  | _ => trivial
theorem extractor_paid (Qa Qs : ℕ) (k x u) : Paid (moveCost a b) (extractor (S := S) C Qa Qs k x u) (if x.isOracle then a else 2 ^ 12 * a + 2 ^ 5 * b) := by
  have led (i run x l r y) : Paid (moveCost (S := S) a b) ((control (Γ := Γ) k i run x l).via (echo r y)) (2110 * a) := via (echo_paid r y) (controlled row ..)
  obtain ⟨w, st, d⟩ := u
  cases x with
  | oracle y => rcases y with y | y | y; exacts [map (one _ le_rfl), map (one _ le_rfl), map ((pen_paid ..).mono (Nat.zero_le _))]
  | corrupt i => trivial
  | ideal c x => cases x <;> exact map (one _ (by simp [moveCost, Move.isOracle]; omega))
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · refine seq b (2110 * a) (by simp [Move.isOracle]; omega) (one _ le_rfl) fun _ => ?_
      split; exacts [Count.rest (led ..) fun _ => trivial, trivial]
    · rw [extractor]; split
      · exact seq _ (b + (2110 * a + (3 * a + 3 * a))) (by simp [Move.isOracle]; omega) (before_paid row ..) fun _ =>
          seq _ _ le_rfl (one _ le_rfl) fun _ => seq _ _ le_rfl (elim trivial fun _ => map (led ..)) fun _ =>
          seq _ _ le_rfl (follow_paid ..) fun _ => Count.rest (after_paid ..) fun _ => trivial
      · trivial
theorem extracting_counts {n : Numbers} {α : Type} {A : Adversary (scheme₃ Γ S) α} (cnt : Counted₃ n A) (Qa Qs : ℕ) : Counted₂ n.extracted (extracting C Qa Qs A) := fun x => by
  have h (a b : ℕ) : Paid (moveCost a b) (extracting C Qa Qs A x) (a * n.q + (2 ^ 12 * a + 2 ^ 5 * b) * n.qM) :=
    map (serve (extractor_paid C row _ _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨calls (c := moveCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp [Numbers.extracted])),
    calls (c := moveCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp [Numbers.extracted]))⟩

end Glaze.Game.Joined.Arguing
