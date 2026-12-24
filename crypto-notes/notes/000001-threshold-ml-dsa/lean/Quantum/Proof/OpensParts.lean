import Quantum.Proof.OpensAt
/-! # The parts of the proof of Opens

These statements are tools of the proof, and no claim names them. A family gives a state for each set T of unshown
addresses. The state at T reads each key of T and no other unshown key. The real run is the sum of its family. The ideal
family keeps safe sets alone, and at T it reads the secrets only through the record and the cells of T and of shown
addresses, so it is the same in both games. -/
noncomputable section
namespace Quantum.Opened
open Classical Common Common.Tell Finset Matrix Function
open scoped ENNReal
variable {Q α Z Y J K C B B' ι : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B']

/-! ## States, families and their sizes -/
abbrev Vc (J K Y B : Type) := (J → K) × Y → B → ℂ
abbrev Fam (J K Y B : Type) := Finset J → Vc J K Y B
abbrev Maps (J K Y B B' : Type) := (J → K) × Y → (B → ℂ) →ₗ[ℂ] (B' → ℂ)
/-- The mean over the key of j. -/
def E (j : J) (f : Vc J K Y B) : Vc J K Y B := fun w b => (∑ κ, f (update w.1 j κ, w.2) b) / Fintype.card K
def sq (f : Vc J K Y B) : ℝ := ∑ w, ∑ b, ‖f w b‖ ^ 2
/-- The norm of the family on the sets that meet p. -/
def fn (p : Finset J → Prop) (Φ : Fam J K Y B) : ℝ := √(∑ T, if p T then sq (Φ T) else 0)
/-- The root of the sum over addresses of the squared parts that read the key. -/
def spr (Φ : Fam J K Y B) : ℝ := √(∑ T, T.card * sq (Φ T))
def app (O : Maps J K Y B B') (Φ : Fam J K Y B) : Fam J K Y B' := fun T w => O w (Φ T w)
/-- The part of a family on one value of the first coordinate. -/
def res (i : ι) (Φ : Fam J K Y (ι × B)) : Fam J K Y B := fun T w b => Φ T w (i, b)
/-- What a node fixes: the cells, the shown addresses, the safe sets and the keys and secrets that fit the record. -/
structure Ctx (J K Y C : Type) where
  (cell : Y → J → C) (shown : Set J) (safe : Set J → Prop) (fit : (J → K) × Y → Prop)
variable (c : Ctx J K Y C)
def Ctx.same (Θ : Set J) (y y' : Y) : Prop := ∀ j ∈ Θ, c.cell y j = c.cell y' j
def Ctx.ok (T : Finset J) : Prop := c.safe (c.shown ∪ T)
def Ctx.Ok : Prop := (∀ Θ Θ', Θ' ⊆ Θ → c.safe Θ → c.safe Θ') ∧ ∀ j ∉ c.shown, ∀ w κ, c.fit (update w.1 j κ, w.2) ↔ c.fit w
/-- The mean over the secrets that fit and have the same cells on Θ. -/
def Ctx.cnd (Θ : Set J) (f : Vc J K Y B) : Vc J K Y B := fun w b =>
  let A := univ.filter fun y => c.fit (w.1, y) ∧ c.same Θ y w.2
  if c.fit w then (∑ y ∈ A, f (w.1, y) b) / A.card else 0
def Split (Φ : Fam J K Y B) : Prop :=
  (∀ T, ∀ j ∉ c.shown, E j (Φ T) = if j ∈ T then 0 else Φ T) ∧ ∀ T, ∀ j ∈ T, j ∈ c.shown → Φ T = 0
/-- Φ₁ under c₁ and Φ₀ under c₀ agree at secrets that fit and have the same cells. -/
def Agree (c₁ c₀ : Ctx J K Y C) (Φ₁ Φ₀ : Fam J K Y B) : Prop := ∀ (T : Finset J) k y₁ y₀,
  c₁.fit (k, y₁) → c₀.fit (k, y₀) → c₁.same (c₁.shown ∪ T) y₁ y₀ → Φ₁ T (k, y₁) = Φ₀ T (k, y₀)
def Good (Φ : Fam J K Y B) : Prop :=
  Split c Φ ∧ (∀ T, ¬ c.ok T → Φ T = 0) ∧ (∀ T w, ¬ c.fit w → Φ T w = 0) ∧ Agree c c Φ Φ
def Shrinks (O : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) : Prop := ∀ v, ∑ b, ‖O v b‖ ^ 2 ≤ ∑ b, ‖v b‖ ^ 2
/-- Contractions that read the key and the cell of j, and equal O₀ unless the key is one of n keys. -/
def Reads (j : J) (n : ℕ) (O : Maps J K Y B B') (O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) : Prop :=
  (∀ w, Shrinks (O w)) ∧ Shrinks O₀ ∧ (∃ A : Finset K, A.card ≤ n ∧ ∀ w, w.1 j ∉ A → O w = O₀) ∧
  ∀ w w', w.1 j = w'.1 j → c.cell w.2 j = c.cell w'.2 j → O w = O w'

/-! ## The steps -/
def stepR (j : J) (O : Maps J K Y B B') (Φ : Fam J K Y B) : Fam J K Y B' := let X := app O Φ
  if j ∈ c.shown then X else fun T =>
    if j ∈ T then X (T.erase j) + X T - E j (X (T.erase j) + X T) else E j (X T + X (insert j T))
def stepI (j : J) (n : ℕ) (O : Maps J K Y B B') (O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) (Φ : Fam J K Y B) : Fam J K Y B' :=
  let X := app O Φ
  if j ∈ c.shown then X else fun T => if c.ok T then ((1 + 2 * n / Fintype.card K : ℝ) : ℂ)⁻¹ •
    (if j ∈ T then X (T.erase j) + X T - E j (X (T.erase j) + X T)
      else app (fun _ => O₀) Φ T + c.cnd (c.shown ∪ T) (E j (X (insert j T)))) else 0
/-- A classical call shows more addresses, and P says which keys and secrets give its answer. -/
def showR (shown : Set J) (P : (J → K) × Y → Prop) (Φ : Fam J K Y B) : Fam J K Y B := fun T' w =>
  if P w then ∑ T ∈ univ.filter fun T : Finset J => T.filter (· ∉ shown) = T', Φ T w else 0
def showI (c' : Ctx J K Y C) (P : (J → K) × Y → Prop) (Φ : Fam J K Y B) : Fam J K Y B := fun T =>
  if c'.ok T then showR c'.shown P Φ T else 0
/-- c' follows c after a classical call with the answer that P marks. -/
def Next (c c' : Ctx J K Y C) (P : (J → K) × Y → Prop) : Prop := c'.cell = c.cell ∧ c.shown ⊆ c'.shown ∧
  (∀ Θ, c'.safe Θ → c.safe Θ) ∧ (∀ w, c'.fit w ↔ c.fit w ∧ P w) ∧ ∀ j ∉ c'.shown, ∀ w κ, P (update w.1 j κ, w.2) ↔ P w
/-- The two games at one node: for each safe set a one-to-one map of secrets keeps its cells and what fits. -/
def Match (c₁ c₀ : Ctx J K Y C) : Prop := c₁.cell = c₀.cell ∧ c₁.shown = c₀.shown ∧ c₁.safe = c₀.safe ∧
  ∀ k Θ, c₁.safe Θ → ∃ π : Y → Y, Injective π ∧ ∀ y, c₁.same Θ (π y) y ∧ (c₁.fit (k, π y) ↔ c₀.fit (k, y))

/-! ## The parts -/
/-- The states of a family are orthogonal, and so a classical step raises no size, summed over distinct answers. -/
def Orth : Prop := ∀ (Y J K C B : Type) [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] (c : Ctx J K Y C)
  (Φ : Fam J K Y B) (F : Finset (Finset J)), Split c Φ → sq (∑ T ∈ F, Φ T) = ∑ T ∈ F, sq (Φ T)
/-- The bounds of a step at an unshown address. -/
def Address : Prop := ∀ (Y J K C B B' : Type) [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B']
  (c : Ctx J K Y C) j n (O : Maps J K Y B B') O₀ (Φ Φ' : Fam J K Y B), c.Ok → j ∉ c.shown → Reads c j n O O₀ →
  Split c Φ → Good c Φ' → let b := 2 * √(n / Fintype.card K : ℝ); let Ψ := stepR c j O Φ; let Ψ' := stepI c j n O O₀ Φ'
  (∀ p : Finset J → Prop, (∀ T, p (insert j T) ↔ p T) → fn p Ψ ≤ fn p Φ ∧ fn p Ψ' ≤ fn p Φ') ∧
  fn (j ∈ ·) Ψ ≤ fn (j ∈ ·) Φ + b * fn (fun _ => True) Φ ∧ fn (j ∈ ·) Ψ' ≤ fn (j ∈ ·) Φ' + b * fn (fun _ => True) Φ' ∧
  fn c.ok (Ψ - Ψ') ≤ fn c.ok (Φ - Φ') + b ^ 2 * fn (fun _ => True) Φ' + b * (fn (j ∈ ·) Φ + fn (j ∈ ·) Φ')
/-- Each step keeps the invariants, and the sum of the real family follows the real run. -/
def Keeps : Prop := ∀ (Y J K C B B' : Type) [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B']
  (c : Ctx J K Y C) (Φ : Fam J K Y B), c.Ok →
  (∀ j n (O : Maps J K Y B B') O₀, Reads c j n O O₀ → (Split c Φ → Split c (stepR c j O Φ)) ∧
    (Good c Φ → Good c (stepI c j n O O₀ Φ)) ∧ ∑ T, stepR c j O Φ T = fun w => O w ((∑ T, Φ T) w)) ∧
  (∀ O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ), (Split c Φ → Split c (app (fun _ => O₀) Φ)) ∧ (Good c Φ → Good c (app (fun _ => O₀) Φ))) ∧
  ∀ c' P, Next c c' P → (Split c Φ → Split c' (showR c'.shown P Φ)) ∧ (Good c Φ → Good c' (showI c' P Φ)) ∧
    ∑ T, showR c'.shown P Φ T = fun w => if P w then (∑ T, Φ T) w else 0
/-- Each step keeps the agreement of the two games, and agreement gives one weight at the empty set. -/
def Twinned : Prop := ∀ (Y J K C B B' : Type) [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B']
  (c₁ c₀ : Ctx J K Y C) (Φ₁ Φ₀ : Fam J K Y B), c₁.Ok → c₀.Ok → Match c₁ c₀ → Good c₁ Φ₁ → Good c₀ Φ₀ → Agree c₁ c₀ Φ₁ Φ₀ →
  (∀ j n (O : Maps J K Y B B') O₀, Reads c₁ j n O O₀ → Agree c₁ c₀ (stepI c₁ j n O O₀ Φ₁) (stepI c₀ j n O O₀ Φ₀)) ∧
  (∀ c₁' c₀' P₁ P₀, Next c₁ c₁' P₁ → Next c₀ c₀' P₀ → c₁'.shown = c₀'.shown → c₁'.safe = c₀'.safe →
    Agree c₁' c₀' (showI c₁' P₁ Φ₁) (showI c₀' P₀ Φ₀)) ∧ (c₁.safe c₁.shown → sq (Φ₁ ∅) = sq (Φ₀ ∅))
end Quantum.Opened
