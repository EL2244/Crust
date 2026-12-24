-- Counterpart under static corruption: `MoulinHelped.Model.CheckTerms`.
import MoulinMajority.Model.CheckBase
import MoulinHelped.Adaptive.Static.Model.Party
/-! This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

The batched check as algebra on all dealt values of one run: the three challenges, the two folds, and the one product
that opens at the end. -/
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
open MoulinMajority.Check (Sums)
variable (P : Plan)

/-- All plain (false) and kept (true) values of a run modulo P. -/
abbrev Dealt := Bool → ℕ → Fp
/-- Evaluates a shared value at the dealt values v. -/
def read (v : Dealt) (x : Affine) : Fp := x v
/-- Each opened relation is true on the values v. -/
def Met (v : Dealt) (l : List OpenedRelation) : Prop := ∀ y ∈ l, onPoints (read v) y.1 = y.2
/-- The number of products in a list of opened relations. -/
def products (l : List OpenedRelation) : ℕ := (l.map fun y => y.1.1.length).sum
/-- What the check needs of its sizes. -/
def Plan.Sized : Prop := P.products ≤ P.k1 * P.k2 ∧ P.second.Ok ∧ P.fourth.Ok ∧ P.k1 + P.k2 ≤ 3183
/-- The number of random elements of Kp that the check takes from the plain deal, without the blind. -/
def Plan.quads : ℕ := 3 + 2 * P.k1 + 2 * P.k2
def Plan.InCheck (b : Bool) (k : ℕ) : Prop := b = false ∧ P.signs + P.masks ≤ k ∧ k < P.signs + P.masks + 8 * P.quads
def Plan.Outside (x : Affine) : Prop := ∀ v v' : Dealt, (∀ b k, ¬ P.InCheck b k → v' b k = v b k) → x v' = x v
def Plan.Reads (l : List OpenedRelation) : Prop := ∀ y ∈ l, (∀ p ∈ y.1.1, P.Outside p.1 ∧ P.Outside p.2) ∧ P.Outside y.1.2

variable (v : Dealt) (l : List OpenedRelation) (r₀ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
def Plan.coin (n : ℕ) : Kp := P.quad (read v) (8 * n)
/-- Mask number m of the second round of the check. -/
def Plan.mask2 (m : ℕ) : Kp := P.quad (read v) (24 + 8 * m)
/-- The left factor of the random product that blinds the check. -/
def Plan.x₀ : Kp := P.quad (read v) (16 * P.k1 + 8)
/-- Its right factor. -/
def Plan.y₀ : Kp := P.quad (read v) (16 * P.k1 + 16)
/-- Mask number m of the fourth round of the check. -/
def Plan.mask4 (m : ℕ) : Kp := P.quad (read v) (16 * P.k1 + 24 + 8 * m)
/-- All opened relations as one inner product, under the powers of the first challenge. -/
def claim1 : InnerProduct := combined (read v) r₀ l
/-- The claim after the first fold, with the masking product in front. -/
def Plan.claim3 : InnerProduct := (P.second.folded (claim1 v l r₀) (P.mask2 v) τ₂ r₁).cons (P.x₀ v) (P.y₀ v)
/-- The claim after the second fold. -/
def Plan.claim5 : InnerProduct := P.fourth.folded (P.claim3 v l r₀ τ₂ r₁) (P.mask4 v) τ₄ r₂
def Plan.field2 (m : ℕ) : Kp := P.second.masked (claim1 v l r₀) (P.mask2 v) m
def Plan.field4 (m : ℕ) : Kp := P.fourth.masked (P.claim3 v l r₀ τ₂ r₁) (P.mask4 v) m
/-- The two factors and the product that open at the end of the check. -/
def Plan.ends : Fin 3 → Kp := let c := P.claim5 v l r₀ τ₂ r₁ τ₄ r₂; ![c.x 0, c.y 0, c.z]
def sumP (n : ℕ) (r : Kp × Kq) (x : ℕ → Fp) : Kp := (wide (fitSum (n, 0) r (ofP x))).1

def Plan.gap1 : Kp := P.second.gap (claim1 v l r₀)
def Plan.gap3 : Kp := P.fourth.gap (P.claim3 v l r₀ τ₂ r₁)
def Plan.gap5 : Kp := (P.claim5 v l r₀ τ₂ r₁ τ₄ r₂).gap 0 1
def Plan.Bad0 : Finset Kp := {r | ¬ Met v l ∧ P.gap1 v l r = 0}
def Plan.Bad1 : Finset Kp := {r | P.gap1 v l r₀ ≠ 0 ∧ P.gap3 v l r₀ τ₂ r = 0}
def Plan.Bad2 : Finset Kp := {r | P.gap3 v l r₀ τ₂ r₁ ≠ 0 ∧ P.gap5 v l r₀ τ₂ r₁ τ₄ r = 0}

def Plan.Alike (v v' : Dealt) : Prop :=
  (∀ b k, ¬ P.InCheck b k → v' b k = v b k) ∧ ∀ i, 3 ≤ i → i < P.quads → P.quad (read v') (8 * i) = P.quad (read v) (8 * i)
def Plan.pairs3 (u : Dealt) (x₀ y₀ : Kp) : InnerProduct := (P.second.folded (combined (read u) r₀ l) 0 0 r₁).cons x₀ y₀
def Plan.change (u : Dealt) (i : ℕ) : Kp :=
  let w : Kp := weightAt (range (P.k2 + 1)) (Nat.cast : ℕ → Fp) 0 r₂
  let c := P.pairs3 l r₀ r₁ v 0 0; let c' := P.pairs3 l r₀ r₁ u 0 0
  let dx := (P.fourth.ext c.x r₂ 0 - P.fourth.ext c'.x r₂ 0) / w
  let dy := (P.fourth.ext c.y r₂ 0 - P.fourth.ext c'.y r₂ 0) / w
  if i < 3 then 0
  else if i < 2 * P.k1 + 1 then P.second.masked (combined (read u) r₀ l) 0 (i - 3) - P.second.masked (combined (read v) r₀ l) 0 (i - 3)
  else if i = 2 * P.k1 + 1 then dx else if i = 2 * P.k1 + 2 then dy
  else P.fourth.masked (P.pairs3 l r₀ r₁ u (P.x₀ v + dx) (P.y₀ v + dy)) 0 (i - (2 * P.k1 + 3)) -
    P.fourth.masked (P.pairs3 l r₀ r₁ v (P.x₀ v) (P.y₀ v)) 0 (i - (2 * P.k1 + 3))
def Plan.Changed (u v' : Dealt) : Prop :=
  (∀ b k, ¬ P.InCheck b k → v' b k = u b k) ∧ ∀ i < P.quads, P.quad (read v') (8 * i) = P.quad (read v) (8 * i) + P.change v l r₀ r₁ r₂ u i
end MoulinHelped.Adaptive
