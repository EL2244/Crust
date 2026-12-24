import Common.Hops.Proof.Eval
import Ogive.Statement.Keeper
/-! # Values of small steps at fixed tables -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
section
variable {Z α β σ : Type} {V : Z → Type} (g : (z : Z) → V z)
/-- All entries, if none is missing. -/
def whole {n : ℕ} (x : Fin n → Option α) : Option (Fin n → α) := if h : ∀ i, (x i).isSome then some fun i => (x i).get (h i) else none
theorem whole_eq_some {n : ℕ} {x : Fin n → Option α} {v : Fin n → α} : whole x = some v ↔ ∀ i, x i = some (v i) := by
  unfold whole
  split_ifs with h
  · exact ⟨fun e i => (by cases e; simp), fun e => congrArg some (funext fun i => by simp [e i])⟩
  · exact ⟨fun e => (by cases e), fun e => (h fun i => by simp [e i]).elim⟩
theorem whole_eq_none {n : ℕ} {x : Fin n → Option α} : whole x = none ↔ ∃ i, x i = none := by
  unfold whole
  split_ifs with h
  · exact ⟨fun e => (by cases e), fun ⟨i, e⟩ => by simpa [e] using h i⟩
  · simpa using h
theorem whole_isSome {n : ℕ} {x : Fin n → Option α} : (whole x).isSome ↔ ∀ i, (x i).isSome := by
  unfold whole; split_ifs with h <;> simpa using h
@[simp] theorem whole_some {n : ℕ} (v : Fin n → α) : whole (fun i => some (v i)) = some v := whole_eq_some.2 fun _ => rfl
@[simp] theorem eval_need (o : Option α) : eval g (need o : OptionT (Prog Z V) α).run = o := rfl
@[simp] theorem eval_test (p : Prop) : eval g (test p : OptionT (Prog Z V) Unit).run = if p then some () else none := rfl
@[simp] theorem eval_mk (p : Prog Z V (Option α)) : eval g (OptionT.mk p).run = eval g p := rfl
@[simp] theorem eval_orElse (s : σ) (x : OptionT (Prog Z V) (α × σ)) :
    eval g (orElse s x) = (eval g x.run).elim (none, s) fun r => (some r.1, r.2) := eval_map g _ _
@[simp] theorem eval_discard (x : OptionT (Prog Z V) α) : eval g (discard x).run = (eval g x.run).map fun _ => () := eval_optionMap g (const α ()) x
@[simp] theorem eval_optionEach {n : ℕ} (x : Fin n → OptionT (Prog Z V) α) : eval g (each n x).run = whole fun i => eval g (x i).run := by
  induction n with
  | zero => exact (whole_eq_some.2 fun i => i.elim0).symm
  | succ n ih =>
    simp only [each, eval_optionBind, eval_optionPure, ih]
    rcases e : eval g (x 0).run with _ | a
    · exact (whole_eq_none.2 ⟨0, e⟩).symm
    rcases e' : whole fun i : Fin n => eval g (x i.succ).run with _ | v
    · obtain ⟨i, hi⟩ := whole_eq_none.1 e'
      exact (whole_eq_none.2 ⟨i.succ, hi⟩).symm
    · exact (whole_eq_some.2 fun i => by cases i using Fin.cases; exacts [e, whole_eq_some.1 e' _]).symm
theorem eval_ite (p : Prop) [Decidable p] (x y : Prog Z V α) : eval g (if p then x else y) = if p then eval g x else eval g y := apply_ite ..
theorem eval_optionIte (p : Prop) [Decidable p] (x y : OptionT (Prog Z V) α) :
    eval g (if p then x else y).run = if p then eval g x.run else eval g y.run := by split_ifs <;> rfl
theorem eval_elim (o : Option β) (x : Prog Z V α) (y : β → Prog Z V α) : eval g (o.elim x y) = o.elim (eval g x) fun b => eval g (y b) := by
  cases o <;> rfl
theorem eval_mapM {ι : Type} (l : List ι) (x : ι → Prog Z V α) : eval g (l.mapM x) = l.map fun i => eval g (x i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_bind, eval_pure, ih, List.map_cons]
theorem eval_digest (hash : Bytes → Prog Z V Out) (pk : PK) (msg : Bytes) :
    eval g (digest hash pk msg) = take 64 (eval g (hash (take 64 (eval g (hash pk.encode)) ++ msg))) := by simp only [digest, eval_bind, eval_pure]
variable {g}
theorem noDraw_need (o : Option α) : NoDraw (need o : OptionT (Prog Z V) α).run := trivial
theorem noDraw_test (p : Prop) : NoDraw (test p : OptionT (Prog Z V) Unit).run := trivial
theorem noDraw_fail : NoDraw (failure : OptionT (Prog Z V) α).run := trivial
theorem noDraw_optionPure (a : α) : NoDraw (pure a : OptionT (Prog Z V) α).run := trivial
theorem noDraw_mk {p : Prog Z V (Option α)} (h : NoDraw p) : NoDraw (OptionT.mk p).run := h
theorem noDraw_lift {p : Prog Z V α} (h : NoDraw p) : NoDraw (OptionT.lift p).run := noDraw_bind h fun _ => trivial
theorem noDraw_orElse {s : σ} {x : OptionT (Prog Z V) (α × σ)} (h : NoDraw x.run) : NoDraw (orElse s x) := noDraw_map _ h
theorem noDraw_optionMap {x : OptionT (Prog Z V) α} (j : α → β) (h : NoDraw x.run) : NoDraw (j <$> x).run := noDraw_optionBind h fun _ => trivial
theorem noDraw_discard {x : OptionT (Prog Z V) α} (h : NoDraw x.run) : NoDraw (discard x).run := noDraw_optionMap _ h
theorem noDraw_optionEach {n : ℕ} {x : Fin n → OptionT (Prog Z V) α} (h : ∀ i, NoDraw (x i).run) : NoDraw (each n x).run := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_optionBind (h 0) fun _ => noDraw_optionBind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_ite {p : Prop} [Decidable p] {x y : Prog Z V α} (h : NoDraw x) (h' : NoDraw y) : NoDraw (if p then x else y) := by
  split_ifs <;> assumption
theorem noDraw_optionIte {p : Prop} [Decidable p] {x y : OptionT (Prog Z V) α} (h : NoDraw x.run) (h' : NoDraw y.run) :
    NoDraw (if p then x else y).run := by split_ifs <;> assumption
theorem noDraw_elim {o : Option β} {x : Prog Z V α} {y : β → Prog Z V α} (h : NoDraw x) (h' : ∀ b, NoDraw (y b)) : NoDraw (o.elim x y) := by
  cases o; exacts [h, h' _]
theorem noDraw_mapM {ι : Type} {l : List ι} {x : ι → Prog Z V α} (h : ∀ i, NoDraw (x i)) : NoDraw (l.mapM x) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
variable {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y))
include h
theorem noDraw_digest (pk : PK) (msg : Bytes) : NoDraw (digest hash pk msg) := noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_accepts (ω : ℕ) (pk : PK) (msg : Bytes) (s : Sig) : NoDraw (accepts hash ω pk msg s) :=
  noDraw_bind (noDraw_bind (noDraw_bind (noDraw_digest h _ _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (h _) fun _ => trivial)
    fun _ => trivial
theorem noDraw_pickOn (ρ : Row) (f : Form) (t C o) : NoDraw (ρ.pickOn f hash t C o) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => trivial
theorem noDraw_steer (ρ : Row) (f : Form) (A t mu w y) : NoDraw (ρ.steer f hash A t mu w y) :=
  noDraw_bind (noDraw_each fun _ => h _) fun _ => noDraw_pickOn h ..
end

variable {f : Form} {Γ : Setting} {α : Type}
/-- A value at each point of the oracles. -/
abbrev Table (f : Form) (Γ : Setting) := (z : Ora f Γ) → z.Ans
variable (g : Table f Γ)
@[simp] theorem eval_fips (y : Bytes) : eval g (fips y) = g (.inl y) := rfl
@[simp] theorem eval_H (x : Point f Γ) : eval (α := no_index x.Ans) g (H x) = g (.inr (.inl x)) := rfl
@[simp] theorem eval_F (x : Keyed Γ) : eval (α := no_index x.Ans) g (F x : Code f Γ _) = g (.inr (.inr x)) := rfl
@[simp] theorem eval_up (p : Code f Γ α) : eval g (up p).run = some (eval g p) := eval_optionLift g p
theorem eval_answer (z : Ora f Γ) : eval g z.answer =
    match z with | .inl y => g (.inl y) | .inr (.inl x) => g (.inr (.inl x)) | .inr (.inr x) => if x.Known then some (g (.inr (.inr x))) else none := by
  rcases z with y | x | x
  · rfl
  · rfl
  · simp only [Ora.answer]; split_ifs <;> rfl
theorem noDraw_fips (y : Bytes) : NoDraw (fips y : Code f Γ _) := noDraw_call _
theorem noDraw_H (x : Point f Γ) : NoDraw (H x) := noDraw_call _
theorem noDraw_F (x : Keyed Γ) : NoDraw (F x : Code f Γ _) := noDraw_call _
theorem noDraw_up {p : Code f Γ α} (h : NoDraw p) : NoDraw (up p).run := noDraw_lift h
theorem noDraw_answer (z : Ora f Γ) : NoDraw z.answer := by
  rcases z with y | x | x
  exacts [noDraw_fips y, noDraw_H x, noDraw_ite (noDraw_map _ (noDraw_F x)) trivial]
end Ogive
