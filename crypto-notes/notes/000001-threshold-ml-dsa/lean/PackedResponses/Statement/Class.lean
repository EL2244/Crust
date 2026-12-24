import Common.Tools.GaussReject
import PackedResponses.Statement.Points
/-! # Packed responses: a nonce on its class

Lemma 1 of proofs/packed-responses.md, for each covariance matrix that it allows. The price of the count of draws in Pingo is a further claim, this file's own. Draws are exact. -/
noncomputable section
namespace PackedResponses
open Classical Finset Function Matrix Real Common
open scoped ENNReal
variable {β : Type}

/-- The 2,816 places of a nonce: 1,280 in the first part and 1,536 in the second. -/
abbrev Place := Fin (5 * 256) ⊕ Fin (6 * 256)
def flat (y : Pair) : Place → ℝ := Sum.elim (y.1 ·) (y.2 ·)
/-- The Gaussian weight φ of covariance S at the centre u, without its constant. -/
def weight (S : Matrix Place Place ℝ) (u : Place → ℝ) (y : Pair) : ℝ≥0∞ :=
  .ofReal (exp (-((flat y - u) ⬝ᵥ S⁻¹ *ᵥ (flat y - u)) / 2))
/-- The premise of Lemma 1: S ⪰ 1183² I, and the first block of S is at least (1.37 p)² I. -/
def Wide (p : ℕ) (S : Matrix Place Place ℝ) : Prop :=
  (S - (1183 ^ 2 : ℝ) • 1).PosSemidef ∧ (S.toBlocks₁₁ - ((1.37 * p) ^ 2 : ℝ) • 1).PosSemidef
/-- Q₀, the draw on all integer pairs. ClassLemma says that the sum of the weights is finite and not 0. -/
def plain (S : Matrix Place Place ℝ) (u : Place → ℝ) : PMF Pair :=
  if h : tsum (weight S u) ≠ 0 ∧ tsum (weight S u) ≠ ⊤ then .normalize _ h.1 h.2 else pure 0
/-- The draw with the same weights on the pairs whose first part lies in the class m modulo p. -/
def onClass (p : ℕ) (S : Matrix Place Place ℝ) (u : Place → ℝ) (m : Vec 5 (ZMod p)) : PMF Pair :=
  given (plain S u) fun y => res p y.1 = m
/-- P₀: a uniform class, then a draw on it. -/
def classed (p : ℕ) [NeZero p] (S : Matrix Place Place ℝ) (u : Place → ℝ) : PMF Pair := (unif _).bind (onClass p S u)
/-- A draw from μ, given a keep with the chance g. -/
def kept (μ : PMF β) (g : β → ℝ≥0∞) : PMF β :=
  Prod.fst <$> given (μ.bind fun b => (b, ·) <$> biased (g b)) fun x => x.2 = true
/-- Y(m): p^1280 times the mass of the class m under Q₀. -/
def classMass (p : ℕ) (S : Matrix Place Place ℝ) (u : Place → ℝ) (m : Vec 5 (ZMod p)) : ℝ :=
  p ^ 1280 * ((plain S u).toOuterMeasure {y | res p y.1 = m}).toReal
/-- The cost Λ_c of one nonce. -/
def cost (γ₀ : ℝ) : ℝ := 2 ^ (-82.5 : ℝ) / γ₀

/-- **Lemma 1,** with the two figures of its proof. The modulus is any integer from 3 on, and each γ₀ above 0 serves: the premise γ₀ ≥ 2^-5 of proofs/packed-responses.md is not needed. -/
def ClassLemma : Prop := ∀ (p : ℕ) [NeZero p], 3 ≤ p → ∀ S u, Wide p S →
  (tsum (weight S u) ≠ 0 ∧ tsum (weight S u) ≠ ⊤) ∧
  (∀ m, |classMass p S u m - 1| < 2 ^ (-42.1 : ℝ)) ∧
  (∑ m, (classMass p S u m - 1) ^ 2) / (p : ℝ) ^ 1280 < (2 : ℝ) ^ (-95.57 : ℝ) ∧
  (∀ E : Set Pair, let a := ((classed p S u).toOuterMeasure E).toReal; let b := ((plain S u).toOuterMeasure E).toReal
    |a - b| ≤ 2 ^ (-42.1 : ℝ) * b) ∧
  ∀ (g : Pair → ℝ≥0∞) (γ₀ : ℝ), (∀ y, g y ≤ 1) → 0 < γ₀ → .ofReal γ₀ ≤ mean (plain S u) g →
    renyi (2 ^ 14) (kept (classed p S u) g) (kept (plain S u) g) ≤ .ofReal (exp ((2 ^ 14 - 1) * cost γ₀))

/-- The number of failed draws before the first kept one, among at most n draws that each fail with the chance δ. The value
n is the abort. -/
def failures (δ : ℝ) : ℕ → PMF ℕ
  | 0 => pure 0
  | n + 1 => (biased (.ofReal δ)).bind fun fails => if fails then (· + 1) <$> failures δ n else pure 0
/-- **The numbers of draws in Pingo.** If a draw fails with a chance δ of at most 2^-12, and on a class with a chance within
1 ± 2^-42.1 of δ, the number of draws costs 2^-83 for a nonce, at each cap on draws. -/
def Draws : Prop := ∀ (δ δ' : ℝ) (n : ℕ), 0 ≤ δ → δ ≤ 1 / 2 ^ 12 → |δ' - δ| ≤ 2 ^ (-42.1 : ℝ) * δ →
  renyi (2 ^ 14) (failures δ' n) (failures δ n) ≤ .ofReal (exp ((2 ^ 14 - 1) / 2 ^ 83))
end PackedResponses
