import Model.Model
set_option linter.unusedSectionVars false
namespace MM
open Lean.Grind
namespace Dealt
variable {F ι Val Ω V : Type} [Field F] (A : Dealt F ι Val Ω V)

/-- The shares sh follow every admissible move that is supported on U. -/
def Moves (U : Val → Prop) (sh : Ω → Val → ι → F) : Prop :=
  ∀ δ, A.Adm δ → (∀ n, ¬ U n → ∀ x, δ n x = 0) → ∀ ω n, ∀ j ∈ A.good n,
    sh (A.shift δ ω) n j = sh ω n j + δ n (A.pt j)

/-- The honest shares s n of value n lie on one polynomial of the deal's degree. -/
def ConsOf (s : Val → ι → F) (n : Val) : Prop := Cons A.pt (A.deg n) (A.good n) (s n)

theorem consOf_move {δ : Val → F → F} (hδ : A.Adm δ) {s s' : Val → ι → F} {n : Val}
    (h : ∀ j ∈ A.good n, s' n j = s n j + δ n (A.pt j)) : A.ConsOf s' n ↔ A.ConsOf s n := by
  constructor
  · rintro ⟨g, h1, h2⟩
    refine ⟨fun x => g x - δ n x, h1.sub (hδ n).1, fun j hj => ?_⟩
    have := h2 j hj
    rw [h j hj] at this
    grind
  · rintro ⟨g, h1, h2⟩
    exact ⟨fun x => g x + δ n x, h1.add (hδ n).1, fun j hj => by simp only [h j hj, h2 j hj]⟩

variable [DecidableEq ι]

/-- The value at 0 of the polynomial through the honest shares. It is the secret when these are consistent. -/
def secretOf (s : Val → ι → F) (n : Val) : F := interp A.pt (A.good n) (s n) 0

theorem fit_eq_secretOf {s : Val → ι → F} {n : Val} {a : F} (h : Fit A.pt (A.deg n) (A.good n) (s n) a) :
    a = A.secretOf s n := Fit.eq_interp (A.good_distinct n) (A.good_ge n) h

theorem ConsOf.fit {A : Dealt F ι Val Ω V} {s : Val → ι → F} {n : Val} (h : A.ConsOf s n) :
    Fit A.pt (A.deg n) (A.good n) (s n) (A.secretOf s n) := by
  obtain ⟨a, ha⟩ := Cons.fit h
  exact A.fit_eq_secretOf ha ▸ ha

theorem secretOf_move {δ : Val → F → F} (hδ : A.Adm δ) {s s' : Val → ι → F} {n : Val}
    (h : ∀ j ∈ A.good n, s' n j = s n j + δ n (A.pt j)) : A.secretOf s' n = A.secretOf s n + δ n 0 := by
  unfold secretOf
  rw [interp_congr h, interp_add, interp_poly (A.good_distinct n) (hδ n).1 (A.good_ge n)]

end Dealt
end MM
