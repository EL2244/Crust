import Graupel.Adaptive.Keygen.Witness.PadSpec
import Graupel.Adaptive.Keys.Witness.Limit
/-! # An idle adversary gives no solver an advantage -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.Control (Long Bad top fixed_false pr_false no_advantage no_forgery refused)
open Graupel.Adaptive.After.Control (bad_none)
open Graupel.Key (leaves_run leaves_served)
open Graupel.Tamper (leaves_late)
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop}
/-- All calls meet P. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only P (k b) | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (u : Only P p) (v : ∀ a, Only P (f a)) : Only P (p.bind f) := by
  induction p with
  | ret a => exact v a
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem Only.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, P x → Only P' (h x s)) {p : Prog Q R α} (u : Only P p) (s) :
    Only P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b) s
  | ask x k ih => exact (hh x s u.1).bind fun r => ih r.1 (u.2 r.1) r.2
theorem Only.keep {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (I : σ → Prop) (hh : ∀ x s, P x → I s → Leaves (fun r => I r.2) (h x s))
    {p : Prog Q R α} (u : Only P p) (s) (i : I s) : Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b (u b) s i
  | ask x k ih => exact (hh x s u.1 i).bind fun r j => ih r.1 (u.2 r.1) r.2 j
end
/-- With no change the output is lost. -/
theorem staged_lost {I I' Q Q' α α' C D Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α') (lost : α')
    (first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)) (early) (choose : C → τ → _) (move : D → τ → _)
    {B : I → Prog ((Q ⊕ D) ⊕ C) (After.Staged R D C) α} (hB : ∀ i, Only (·.isRight) (B i)) (i) :
    Leaves (· = lost) ((After.staged ν host last lost first early choose move).run B i) := by
  unfold Layer.run aside
  refine Leaves.map _ (leaves_served (P := (· = lost)) _ ?_ _)
  refine Leaves.bind (P := fun y : I × (Bool × τ ⊕ Bool × σ) => y.2.isLeft) (Leaves.map _ (.of_forall (fun _ => rfl) _)) fun y h => ?_
  refine Leaves.bind (Only.keep (fun s : Bool × τ ⊕ Bool × σ => s.isLeft) (fun x s hx hs => ?_) (hB y.1) y.2 h) fun r h => ?_
  · rcases x with x | c
    · exact absurd hx (by simp)
    rcases s with ⟨_ | _, t⟩ | s
    · exact Leaves.map _ (.of_forall (fun _ => rfl) _)
    · exact rfl
    · exact absurd hs (by simp)
  · obtain ⟨a, ⟨b, t⟩ | s⟩ := r
    · exact rfl
    · exact absurd h (by simp)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {h : Party}
theorem only_choice {B : (solo T N h F c).Adversary} (none : Only (fun _ => False) (B ())) (y) : Only (·.isRight) (Solo.forger T N F c h B y) := by
  unfold Solo.forger reseeded
  refine Only.bind (p := sample _) (fun _ => trivial) fun s => ?_
  refine Only.bind (Only.serve (P := fun x : After.Call After.ideal F T N => x.isRight) (fun x b hx => ?_) ?_ _) fun _ => trivial
  · rcases x with x | x
    · exact absurd hx (by simp)
    · exact ⟨rfl, fun _ => trivial⟩
  unfold Layer.run aside
  refine Only.bind (Only.serve (P := fun z : After.Call After.ideal F T N ⊕ Keygen.Whole.Stream => ∃ x, z = .inl x ∧ x.isRight)
    (fun x b hx => ?_) ?_ _) fun _ => trivial
  · obtain ⟨x, rfl, hx⟩ := hx
    exact ⟨hx, fun _ => trivial⟩
  refine Only.bind ?_ fun y => Only.bind (Only.serve (P := fun _ => False) (fun _ _ h => h.elim) (p := B y.1) none _) fun _ => trivial
  unfold toIdeal
  refine Only.bind (p := sample _) (fun _ => trivial) fun _ => Only.bind (p := sample _) (fun _ => trivial) fun _ =>
    Only.bind (p := sample _) (fun _ => trivial) fun _ => Only.bind (p := sample _) (fun _ => trivial) fun _ =>
    Only.bind (p := sample _) (fun _ => trivial) fun _ => Only.bind (p := sample _) (fun _ => trivial) fun _ => ?_
  dsimp only
  split_ifs
  · exact ⟨⟨_, rfl, rfl⟩, fun _ _ => trivial⟩
  · exact fun _ => trivial
attribute [local irreducible] Leaves in
theorem quiet {B : After.Adversary After.ideal F T N} (o : ∀ y, Only (·.isRight) (B y)) :
    After.advCollision F T N B = 0 ∧ ∀ i, Leaves Bad (After.central F T N B i) := by
  have fr : ∀ i, Leaves Bad ((After.front After.ideal F T N).run B i) := fun i =>
    (staged_lost _ _ _ _ _ _ _ _ o i).mono fun a e => e ▸ bad_none
  refine ⟨?_, fun i => After.leaves_through (fun _ h => h) bad_none (After.leaves_through (fun _ h => h) bad_none fr) i⟩
  unfold After.advCollision Graupel.collision odds
  rw [fixed_false]; · rfl
  exact Leaves.bind (staged_lost _ _ _ _ _ _ _ _ o ()) fun o h => by subst h; unfold Leaves; show decide _ = false; simp

/-! ## The solvers of the way back -/
section
variable {S : After.Caller After.ideal} (b : ∀ i, Leaves Bad (S i)) (rel : Bool)
include b
attribute [local irreducible] Leaves in
theorem rows_bad (s a rows i) : Leaves Bad (Back.fresh ((Back.toRows s a rows).run S) i) := by
  have t : ∀ i, Leaves Bad ((Back.toRows s a rows).run S i) := leaves_run _ b fun
    | _, .inl _, _ | _, .inr (false, _), _ => by unfold Leaves; exact bad_none
    | a, .inr (true, _), h => by unfold Leaves; exact h
  refine leaves_run (After.toStatic Back.exactly) (leaves_run (After.toInner Back.exactly) t
    (leaves_late (P := Bad) (P' := Bad) (fun a _ h => ?_) bad_none)) (leaves_late (P := Bad) (P' := Bad) (fun a _ h => ?_) bad_none) i <;>
    unfold Leaves <;> exact h
omit b in
theorem judge_false {X} (l : ∀ i, Leaves Bad (X i)) : Leaves (· = false) ((Back.judge rel).run X ()) :=
  leaves_run (Back.judge rel) l (leaves_late (P := Bad) (P' := (· = false)) (fun _ _ h => Release.via_leaves _ (no_forgery _ _ h _)) rfl) ()
attribute [local irreducible] Back.judge Back.fresh Back.toRows Layer.run in
theorem solving_false {β : Type} (rows) : Leaves (· = false) (Back.solving rel S (β := β) rows) := fun _ _ =>
  Release.via_leaves _ (judge_false rel (rows_bad b _ _ _))
attribute [local irreducible] Leaves in
theorem long_zero : World.rom.nma65 true (Back.toLong rel S) = 0 := by
  have lost : (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = []) ([], ⟨[], 0, fun _ => false⟩) := .inr rfl
  have o (X) (l : ∀ i, Leaves Bad (X i)) (i) : Leaves (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = []) ((Back.toForger rel).run X i) := by
    unfold Back.toForger
    split_ifs <;> refine leaves_run _ l (leaves_late (P := Bad) (P' := fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = [])
      (fun a s h => ?_) lost) i <;> cases a <;> with_unfolding_all show _ ∨ _
    exacts [.inr rfl, .inl (h _ rfl), .inr rfl, .inl (h _ rfl)]
  have all (i) : Leaves (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = []) (Back.toLong rel S i) := (top _).bind fun
    | none, _ => by unfold Leaves; exact lost
    | some sk, _ => (top _).bind fun _ _ => (top _).bind fun _ _ => (top _).bind fun _ _ => (top _).bind fun _ _ => o _ (rows_bad b _ _ _) i
  refine pr_false _ ((top _).bind fun k _ => (all k.1).bind fun x hx => ?_)
  obtain ⟨m, s⟩ := x
  refine Leaves.bind (P := Not) (refused _ _ _ hx) fun a h => ?_
  with_unfolding_all exact fun e => h e.1
end
attribute [local irreducible] Leaves in
theorem idle : Idle := fun T N loads D E F c f h => by
  constructor
  · obtain ⟨a, b⟩ := quiet (only_choice (B := guess T N h F loads D (c := c) fun _ => pure f) fun _ => trivial)
    exact ⟨a, After.Control.no_ideal _ b, (After.Control.no_lower _ b _).1, (After.Control.no_lower _ b _).2, After.Control.no_key _ b _⟩
  obtain ⟨a, b⟩ := quiet (only_choice (B := Back.guess T N loads D F c h (Pads.padding T N loads D F c fun _ => pure f)) fun _ _ => trivial)
  refine ⟨a, ?_, ?_⟩
  · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (After.Control.no_ideal _ b) (After.Control.no_lower _ b _).1)
      (After.Control.no_lower _ b _).2).trans (by simp)
  have x := no_advantage IdealKeygen.circular (fun _ _ _ => rfl) (solving_false b c.late _ : Leaves _ (Back.toCircular c.late _))
  have y := no_advantage IdealKeygen.openingLwe (fun _ _ _ => rfl) (solving_false b c.late _ : Leaves _ (Back.toOpening c.late _))
  have rate : Back.longRate ≤ 1 - 2 ^ (-20 : ℝ) + 2 ^ (-20 : ℝ) := by
    rw [sub_add_cancel]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((mean_le_one _ fun _ => by split_ifs <;> simp).trans_eq ENNReal.ofReal_one.symm)
  have small : (2 : ℝ) ^ (-20 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have two : (2 : ℝ) ^ (-196 : ℝ) = 2 * 2 ^ (-197 : ℝ) := by
    rw [show (-196 : ℝ) = 1 + -197 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  refine le_of_eq_of_le (congrArg₂ (· + ·) (congrArg₂ (· + ·) x y) (congrArg _ (congrArg (· + _) (congrArg _ (long_zero b c.late))))) ?_
  rw [add_zero, zero_add, mul_zero, zero_add, two]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end Graupel.Adaptive.Keygen.Control.Padding
