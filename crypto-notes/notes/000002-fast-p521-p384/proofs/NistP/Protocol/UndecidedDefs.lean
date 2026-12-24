import NistP.Protocol.VartimeApi

/-!
# Routines that seldom give up (definitions)

A fast sum may answer `Z = 0`, "undecided". The contracts here say that it does so only for few points, or at few relations
between its points. Those for four scalars speak of true equations only; nothing is said of false signatures.
`NistP.Protocol.Undecided` and `UndecidedHalf` turn them into probabilities for honest inputs.
-/
namespace NistP.Vartime
open Finset
variable {C : Curve}

/-- For scalars outside a set of at most `E`, at most `N` finite points `P` leave `a G + b P` inconclusive. -/
def Seldom2 (f : C.S → C.S → C.Point → Fast C) (E N : ℕ) : Prop :=
  ∃ bad : Finset C.S, #bad ≤ E ∧ ∀ a ∉ bad, ∀ b ∉ bad,
    ∃ S : Finset C.Point, #S ≤ N ∧ ∀ P ∉ S, P ≠ 0 → (f a b P).2.2 ≠ 0

/-- For numbers `k₀`, `k₁` and a target `τ` in `dom` there is a list of at most `M` relations, none of them trivial, that
serves all `t`, `P` and `Q`: if `k₀ P + k₁ Q + t G` is the target and the routine leaves it inconclusive, one of the
relations holds between `P`, `Q` and `G`. -/
def Seldom4 (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C)
    (dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop) (M : ℕ) : Prop :=
  ∀ k₀ k₁ τ, dom k₀ k₁ τ → ∃ S : Finset (C.S × C.S × C.S), #S ≤ M ∧ 0 ∉ S ∧
    ∀ (t : C.S) P Q, P ≠ 0 → Q ≠ 0 →
      k₀ • P + k₁ • Q + t • C.G = τ.1 • P + τ.2.1 • Q + τ.2.2 • C.G →
      (g k₀ k₁ (t.val % 2 ^ h : ℕ) (t.val / 2 ^ h : ℕ) true P Q).2.2 = 0 →
      ∃ r ∈ S, r.1 • P + r.2.1 • Q + r.2.2 • C.G = 0

/-- For numbers `k₀`, `k₁`, a target `τ` in `dom` and `t` outside a set of at most `E`, at most `N` finite points `P` have a
`Q` for which `k₀ P + k₁ Q + t G` is the target and is left inconclusive. -/
def SeldomKey (h : ℕ) (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C)
    (dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop) (E N : ℕ) : Prop :=
  ∀ k₀ k₁ τ, dom k₀ k₁ τ → ∃ bad : Finset C.S, #bad ≤ E ∧ ∀ t ∉ bad, ∃ S : Finset C.Point, #S ≤ N ∧
    ∀ P ∉ S, ∀ Q, P ≠ 0 → Q ≠ 0 → k₀ • P + k₁ • Q + t • C.G = τ.1 • P + τ.2.1 • Q + τ.2.2 • C.G →
      (g k₀ k₁ (t.val % 2 ^ h : ℕ) (t.val / 2 ^ h : ℕ) true P Q).2.2 ≠ 0

/-- A proposal of two numbers below `2^l` that are not both even, as those of Euclid's algorithm are. -/
def Hint.Fits (x : Hint) (l : ℕ) : Prop := x.u < 2 ^ l ∧ x.v < 2 ^ l ∧ (x.u % 2 = 1 ∨ x.v % 2 = 1)

/-- The same with a product below `2^s`, so that one number may be long if the other is short. -/
def Hint.Short (x : Hint) (l s : ℕ) : Prop := x.Fits l ∧ x.u * x.v < 2 ^ s

/-- The two numbers have no common factor, and one of them is at least `2^w`. -/
def Hint.Lowest (x : Hint) (w : ℕ) : Prop := x.u.Coprime x.v ∧ (2 ^ w ≤ x.u ∨ 2 ^ w ≤ x.v)

/-- The numbers and the target of `plainSetup` for such a proposal. -/
def plainDom (l : ℕ) (k₀ k₁ : ℤ) (τ : ℤ × ℤ × ℤ) : Prop :=
  |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧ (k₀ % 2 = 1 ∨ k₁ % 2 = 0) ∧ τ = (0, 1, 0)

/-- The numbers and the targets of `oddSetup` for such a proposal. -/
def oddDom (l : ℕ) (k₀ k₁ : ℤ) (τ : ℤ × ℤ × ℤ) : Prop :=
  |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧ k₀ % 2 = 1 ∧ k₁ % 2 = 1 ∧
    τ ∈ [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The part of `dom` that comes from proposals in lowest terms. -/
def lowestDom (dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop) (w : ℕ) (k₀ k₁ : ℤ) (τ : ℤ × ℤ × ℤ) : Prop :=
  dom k₀ k₁ τ ∧ IsCoprime (k₀ - τ.1) (k₁ - τ.2.1) ∧ (2 ^ w ≤ |k₀ - τ.1| ∨ 2 ^ w ≤ |k₁ - τ.2.1|)

end NistP.Vartime
