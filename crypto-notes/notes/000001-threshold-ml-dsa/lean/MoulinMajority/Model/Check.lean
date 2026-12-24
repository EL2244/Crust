import MoulinMajority.Model.CheckTerms
/-! The unpacked check and the degree test on abstract uniform coins, for any sums that the coordinator returns. The
soundness step in the game is CheckSound of Model/Steps. -/
open Common
noncomputable section
namespace MoulinMajority.Check
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open scoped ENNReal

/-- The product test passes. -/
def Passes (P : Plan) (v : Dealt) (l : List OpenedRelation) (r₀ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp) : Prop :=
  let e := P.ends v l r₀ τ₂ r₁ τ₄ r₂; e 0 * e 1 = e 2
/-- The degree test on the error e: its random combination is 0 in both fields. -/
def Fits (n : ℕ × ℕ) (e : Vals) (r : Kp × Kq) : Prop := fitSum n r e = 0
/-- The error is not 0 on the values or on their blind, modulo P or modulo q. -/
def Wrong (n : ℕ × ℕ) (e : Vals) : Prop := (∃ k < n.1 + 8, (e k).1 ≠ 0) ∨ ∃ k < n.2 + 16, (e k).2 ≠ 0
/-- A statement for the plan of each valid task, all dealt values, and each list of at most 2^22 opened relations with no
more products than the plan has. -/
def Each (p : Plan → Dealt → List OpenedRelation → Prop) : Prop :=
  ∀ (G : Setup) (t : Task G) v l, t.Ok → products l ≤ t.plan.products → l.length ≤ 2 ^ 22 → p t.plan v l
/-- After a false relation, or with an error in at most 2^22 values modulo P or 2^18 values modulo q, both tests pass with
chance at most 2^-329.2, whatever sums the coordinator returns. -/
def Sound : Prop := Each fun P v l => ∀ (n : ℕ × ℕ) (e : Vals), n.1 ≤ 2 ^ 22 → n.2 ≤ 2 ^ 18 → (¬ Met v l ∨ Wrong n e) →
  ∀ (τ₂ : Kp → Kq → Sums) (τ₄ : Kp → Kq → Kp → Sums),
  mean (unif Kp) (fun r₀ => mean (unif Kq)
    fun s => mean (unif Kp) fun r₁ =>
    mean (unif Kp) fun r₂ =>
    if Passes P v l r₀ (τ₂ r₀ s) r₁ (τ₄ r₀ s r₁) r₂ ∧ Fits n e (r₀, s) then 1 else 0) ≤ .ofReal (2 ^ (-329.2 : ℝ))
/-- The sums that an honest coordinator returns. -/
def TrueSums (P : Plan) (v : Dealt) (l : List OpenedRelation) (r₀ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) : Prop :=
  (∀ m < 2 * P.k1 - 2, nth τ₂ m = P.field2 v l r₀ m) ∧ ∀ m < 2 * P.k2, nth τ₄ m = P.field4 v l r₀ τ₂ r₁ m
/-- True relations pass the product test on true sums at all coins, and the error 0 passes the degree test. The check that parties run (Model/Party) also refuses a last coin in 1 to k2, which this statement leaves out. -/
def Complete : Prop := Each fun P v l => Met v l → ∀ r₀ τ₂ r₁ τ₄ r₂, TrueSums P v l r₀ τ₂ r₁ τ₄ →
  Passes P v l r₀ τ₂ r₁ τ₄ r₂ ∧ ∀ n s, Fits n 0 (r₀, s)
end MoulinMajority.Check
