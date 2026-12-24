import LowerBounds.Joint.Statement.Nonce

/-!
# A jointly secret nonce is an oblivious transfer

Statements only; `LowerBounds.Joint.Main` proves each claim.

`ClaimCallsBox` says that hiding a uniform nonce costs oblivious transfers for each coordinate. Here is a
converse. Split the signers into two sides that hold shares `y₁ + y₂ = Y` modulo `q` of one coordinate, uniform on
`2 δ` consecutive values and hidden from both sides. The first side sends `y₁ + x δ` for a bit `x`, so the second sees `Y + x δ`. As
nothing wraps, the outer thirds of its range show `x` and the middle third hides it, and the sender cannot tell which
happened. This is Rabin's oblivious transfer, with erasure chance 1/2, against parties that follow the protocol. It is a two-party
protocol when the two sides make the shares with no dealer or helper and each may be corrupt, so among at most `2 T - 2`
parties. Only uniform nonces are covered.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

open Classical in
/-- The weight of an event. -/
def pr {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω, if E ω then w ω else 0

/-- Given the view `v`, the value `Y` is uniform on `0, …, n - 1`. -/
def HiddenUniform {Ω V : Type*} [Fintype Ω] (w : Ω → ℝ) (v : Ω → V) (Y : Ω → ℕ) (n : ℕ) : Prop :=
  (∀ ω, Y ω < n) ∧ ∀ a, ∀ t < n, pr w (fun ω => v ω = a ∧ Y ω = t) = pr w (fun ω => v ω = a) / n

/-- **Rabin's oblivious transfer from one coordinate.** With `3 δ ≤ q` (for the standard's nonce `δ = 2^19`): outside the
middle third the receiver reads `x`; inside it, its view has the same weight for both bits; and the middle third occurs
with chance 1/2 whatever the sender sees and sends. -/
def ClaimNonceGivesOT : Prop :=
  ∀ {Ω V₁ V₂ : Type} [Fintype Ω] (w : Ω → ℝ) (q δ : ℕ) (v₁ : Ω → V₁) (v₂ : Ω → V₂) (y₁ : V₁ → ZMod q)
    (y₂ : V₂ → ZMod q) (Y : Ω → ℕ), 3 * δ ≤ q → (∀ ω, y₁ (v₁ ω) + y₂ (v₂ ω) = Y ω) →
    HiddenUniform w v₁ Y (2 * δ) → HiddenUniform w v₂ Y (2 * δ) →
    let seen (x : Bool) (ω : Ω) : ℕ := (y₁ (v₁ ω) + (if x then δ else 0 : ℕ) + y₂ (v₂ ω)).val
    (∀ x ω, (seen x ω < δ → x = false) ∧ (2 * δ ≤ seen x ω → x = true)) ∧
    (∀ a o, δ ≤ o → o < 2 * δ →
      pr w (fun ω => v₂ ω = a ∧ seen false ω = o) = pr w (fun ω => v₂ ω = a ∧ seen true ω = o)) ∧
    ∀ x a, pr w (fun ω => v₁ ω = a ∧ δ ≤ seen x ω ∧ seen x ω < 2 * δ) = pr w (fun ω => v₁ ω = a) / 2

/-- How well the test `φ` tells the pair of the view and `Y` from the pair of the view and a fresh uniform value. -/
def gap {Ω V : Type*} [Fintype Ω] (w : Ω → ℝ) (v : Ω → V) (Y : Ω → ℕ) (n : ℕ) (φ : V → ℕ → ℝ) : ℝ :=
  |∑ ω, w ω * φ (v ω) (Y ω) - ∑ ω, w ω * ((∑ t ∈ range n, φ (v ω) t) / n)|

/-- **The same for efficient parties.** No hiding is assumed. Each test `ψ` of the receiver on an erased bit, and each test
`ψ'` of the sender on whether the bit was erased, has an advantage bounded by that of tests on the nonce which run `ψ` or
`ψ'` once and compare two numbers. So a nonce hidden from efficient parties gives a transfer secure against them. -/
def ClaimNonceGivesOTTests : Prop :=
  ∀ {Ω V₁ V₂ : Type} [Fintype Ω] (w : Ω → ℝ) (q δ : ℕ) (v₁ : Ω → V₁) (v₂ : Ω → V₂) (y₁ : V₁ → ZMod q)
    (y₂ : V₂ → ZMod q) (Y : Ω → ℕ), 0 < δ → 3 * δ ≤ q → (∀ ω, y₁ (v₁ ω) + y₂ (v₂ ω) = Y ω) → (∀ ω, Y ω < 2 * δ) →
    let seen (x : Bool) (ω : Ω) : ℕ := (y₁ (v₁ ω) + (if x then δ else 0 : ℕ) + y₂ (v₂ ω)).val
    let mid (o : ℕ) : ℝ := if δ ≤ o ∧ o < 2 * δ then 1 else 0
    (∀ ψ : V₂ → ℕ → ℝ,
      |∑ ω, w ω * (mid (seen false ω) * ψ (v₂ ω) (seen false ω)) - ∑ ω, w ω * (mid (seen true ω) * ψ (v₂ ω) (seen true ω))| ≤
        gap w v₂ Y (2 * δ) (fun a t => mid t * ψ a t) + gap w v₂ Y (2 * δ) fun a t => mid (t + δ) * ψ a (t + δ)) ∧
    ∀ (ψ' : V₁ → ℝ) (x : Bool), |∑ ω, w ω * (mid (seen x ω) * ψ' (v₁ ω)) - (∑ ω, w ω * ψ' (v₁ ω)) / 2| =
      gap w v₁ Y (2 * δ) fun a t => mid (t + if x then δ else 0) * ψ' a

/-! ## A shared product -/

/-- Shares `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` of a random product: five uniform values, and `c₂` makes
`(a₁ + a₂) (b₁ + b₂) = c₁ + c₂`. -/
structure Triple (F : Type) where
  (a₁ b₁ c₁ a₂ b₂ : F)
  deriving Fintype

namespace Triple
variable {F : Type} [Field F] (t : Triple F)
/-- The second side's share of the product. -/
def c₂ : F := (t.a₁ + t.a₂) * (t.b₁ + t.b₂) - t.c₁
/-- What the sender, the first side, sees: its shares, and the receiver's message `(a₂, x - b₂)` for the choice `x`. -/
def senderSees (x : F) : F × F × F × F × F := (t.a₁, t.b₁, t.c₁, t.a₂, x - t.b₂)
/-- The sender's reply for the offers `m₀` and `m₁`, computed from what it sees. -/
def reply (m₀ m₁ : F) (s : F × F × F × F × F) : F × F :=
  (m₁ - m₀ - s.1, m₀ + s.1 * s.2.2.2.2 + s.2.2.1 - (s.1 + s.2.2.2.1) * s.2.1)
/-- What the receiver sees: its shares and the reply. -/
def receiverSees (m₀ m₁ x : F) : (F × F × F) × F × F := ((t.a₂, t.b₂, t.c₂), reply m₀ m₁ (t.senderSees x))
end Triple

/-- **One shared product gives an oblivious linear evaluation.** In two messages the receiver learns `m₀ + x (m₁ - m₀)`, which
is `m₀` or `m₁` for a bit `x`. The sender's view takes each value equally often for all `x`, and the receiver's for all offers
with the same result. -/
def ClaimProductGivesOT : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F],
    (∀ (t : Triple F) (m₀ m₁ x : F), let v := t.receiverSees m₀ m₁ x
      v.1.2.2 - v.1.1 * v.1.2.1 + v.2.2 + v.2.1 * x = m₀ + x * (m₁ - m₀)) ∧
    (∀ x x' s, #{t : Triple F | t.senderSees x = s} = #{t : Triple F | t.senderSees x' = s}) ∧
    ∀ m₀ m₁ m₀' m₁' x v, m₀ + x * (m₁ - m₀) = m₀' + x * (m₁' - m₀') →
      #{t : Triple F | t.receiverSees m₀ m₁ x = v} = #{t : Triple F | t.receiverSees m₀' m₁' x = v}

end LowerBounds.Joint
