import Gyre.Async.Witness.Keygen.Nice
/-! # Runs with a count of their steps -/
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
/-- A process starts only at one of the parties 0 to 3. -/
def Small : Act ℕ A → Prop
  | .start q _ => q < 4
  | _ => True
/-- At most n steps lead from the first state to the second. -/
inductive Upto (c : Ctx K A ℕ) (F : Faults) : ℕ → State ℕ A → State ℕ A → Prop
  | refl (n σ) : Upto c F n σ σ
  | tail {n σ τ υ a} : Upto c F n σ τ → Nice a → Small a → c.step F a τ = some υ → Upto c F (n + 1) σ υ
variable {c : Ctx K A ℕ} {F : Faults} {σ σ' σ'' : State ℕ A} {n m : ℕ}
theorem Upto.steps (h : Upto c F n σ σ') : Steps c F σ σ' := by
  induction h with
  | refl => exact .refl
  | tail _ hn _ h ih => exact ih.trans (Steps.act h hn)
theorem Upto.mono (h : Upto c F n σ σ') (l : n ≤ m := by first | omega | decide | simp) : Upto c F m σ σ' := by
  induction h generalizing m with
  | refl => exact .refl ..
  | tail _ hn hs h ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    exact .tail (ih (by omega)) hn hs h
theorem Upto.act {a : Act ℕ A} (h : c.step F a σ = some σ') (hn : Nice a := by first | trivial | assumption)
    (hs : Small a := by first | trivial | assumption) : Upto c F 1 σ σ' := .tail (.refl 0 σ) hn hs h
theorem Upto.trans (h : Upto c F n σ σ') (h' : Upto c F m σ' σ'') : Upto c F (n + m) σ σ'' := by
  induction h' with
  | refl => exact h.mono
  | tail _ hn hs k ih => exact .tail (ih h) hn hs k
instance : CoeOut (Upto c F n σ σ') (Steps c F σ σ') := ⟨Upto.steps⟩
end JoinRun.Kg
end Gyre.Async
