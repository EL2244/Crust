import ExactSeeds.Proof.Plan
import LowerBounds.Exact.Proof.Step
import Common.Tools.Given
/-! # Drivers of one attempt as strategies

A bound between two ways to answer a driver needs a proof only for drivers that draw nothing. A driver that draws nothing
and starts one attempt is a strategy: a message, a lie or none at each of the two tests, and named summands of the gate,
each a function of what has shown. Its result and the last state are functions of all that the attempt can show. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Online
open LowerBounds.Exact (law fixedHash Plain)
open scoped BigOperators ENNReal

/-- Answers that make no calls. -/
abbrev PlainCore (δ : Type) := Core Empty (fun _ => Unit) δ
/-- All that an attempt can show before its response: the high bits, the answers of both tests, and the low part under the
gate with the masks on the places in doubt. -/
abbrev Shown := Tops × Option (Leak 6) × Option (Leak 5) × Vec 6 ℤ × Option Band
/-- Both tests showed nothing. -/
def Shown.Clear (v : Shown) : Prop := v.2.1 = none ∧ v.2.2.1 = none

/-- The choices of a driver that draws nothing, for an attempt that takes a message. -/
structure Strategy (f : ℕ) where
  msg : Bytes
  lieW : Tops → Option Chal
  lieY : Tops → Option (Leak 6) → Option Chal
  named : Tops → Option (Leak 5) → Vec 6 ℤ
  range : ∀ w1 o k, 0 ≤ named w1 o k ∧ named w1 o k ≤ f * 1023
/-- All steps after the high bits and before the response. The gate opens only if the first test showed nothing. -/
def Strategy.after {f : ℕ} {δ : Type} (σ : Strategy f) (core : PlainCore δ) (w1 : Tops) (h : δ) : Plain Shown := do
  let o1 ← core.low h (σ.lieW w1)
  let o2 ← core.nonce h o1.isNone (σ.lieY w1 o1)
  let v ← if o1 = none then core.window h o2.isNone (σ.named w1 o2) else pure (0, none)
  pure (w1, o1, o2, v)
/-- The whole attempt before the response, with the hidden data. -/
def Strategy.play {f : ℕ} {δ : Type} (σ : Strategy f) (core : PlainCore δ) : Plain (Shown × δ) := do
  let x ← core.top (← core.make 0 none) σ.msg
  pure (← σ.after core x.1 x.2, x.2)
/-- How a driver ends: whether it asks for the response, the stage at which it leaves the attempt, and its result. A driver
that stops early has an ending that does not read the later parts. -/
structure Ending (α : Type) where
  takes : Shown → Prop
  clear : ∀ v, takes v → v.Clear
  stage : Shown → Stage
  out : Shown → Option Sig → α
/-- The result and the last state. -/
def Ending.last {α δ : Type} (E : Ending α) (msg : Bytes) (release : δ → Option Sig) (x : Shown × δ) : α × State δ :=
  let sig := if E.takes x.1 then release x.2 else none
  (E.out x.1 sig, ⟨[⟨x.2, E.stage x.1, msg⟩], (sig.elim [] fun σ => [(msg, some σ)]) ++ [(msg, none)]⟩)

/-- A bound between two ways to answer holds for all drivers if it holds for those that draw nothing. -/
def Draws : Prop := ∀ (S : Setting) (α δ₁ δ₂ : Type) (c₁ : PlainCore δ₁) (c₂ : PlainCore δ₂) (g₁ : α × State δ₁ → ℝ≥0∞)
    (g₂ : α × State δ₂ → ℝ≥0∞) (k e : ℝ≥0∞) (N : ℕ), (∀ r, g₁ r ≤ 1) → (∀ r, g₂ r ≤ 1) → k ≠ ⊤ →
  (∀ P : Driver α, NoDraw P → P.Starts N → mean (run S c₁ P) g₁ ≤ k * mean (run S c₂ P) g₂ + e) →
  ∀ P : Driver α, P.Starts N → mean (run S c₁ P) g₁ ≤ k * mean (run S c₂ P) g₂ + e
/-- A driver that draws nothing and starts at most one attempt starts none, or leaves it ready, or spoils it, or plays a
strategy. The form does not depend on how the attempt is answered. -/
def Forms : Prop := ∀ (S : Setting) (α : Type) (P : Driver α), NoDraw P → P.Starts 1 →
  (∃ x, ∀ (δ : Type) (core : PlainCore δ), run S core P = PMF.pure (x, ⟨[], []⟩)) ∨
  (∃ x, ∀ (δ : Type) (core : PlainCore δ),
    run S core P = (law (core.make 0 none)).map fun h => (x, ⟨[⟨h, .ready, []⟩], []⟩)) ∨
  (∃ k : Vec 5 ℤ → α, ∀ (δ : Type) (core : PlainCore δ), run S core P =
    (law (core.make 0 none)).bind fun h => (law (core.spoil h)).map fun y => (k y, ⟨[⟨h, .closed, []⟩], []⟩)) ∨
  ∃ (σ : Strategy S.f) (E : Ending α), ∀ (δ : Type) (core : PlainCore δ),
    run S core P = (law (σ.play core)).map (E.last σ.msg core.release)
end ExactSeeds.Proof.One
