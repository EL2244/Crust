import Refine.MoulinMajority.Proof.Engine.Ext
import Rust.MoulinMajority.Funs.Fold
import MoulinMajority.Model.Task
open MoulinMajority.Check
/-! # The readings for the two folds

The check joins all relations into one claim ⟨x, y⟩ = z on elements of the check's field mod P, and shrinks it twice. Each fold reads x
and y as values of polynomials, opens their product H at enough points under masks, and evaluates all three at a coin. -/
noncomputable section
namespace Refine.Moulin.Eng
open Finset Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open MoulinMajority.Check (weightAt)
open Refine.Moulin (KIs FpOk fpOf)
abbrev MClaim := InnerProduct
variable (P : MoulinMajority.Plan)

/-- The relation that place p of the factors belongs to, where relation j has ps[j] products: the count of relations that end
at or before p. -/
def relOf (ps : List ℕ) (p : ℕ) : ℕ := ((List.range ps.length).filter fun j => (ps.take (j + 1)).sum ≤ p).length
/-- The code's claim c holds the model's claim M. Entry p of x is its factor times the weight of its relation, w r^j for
relation j; further entries of x stand in tail, each with the factor 1; entries past those of y are zero. -/
structure ClaimIs (c : relations.Claim) (w r : Kp) (M : MClaim) : Prop where
  first : KIs c.first w
  ratio : KIs c.r r
  xs : ∀ x ∈ c.x.val, FpOk x
  ys : ∀ y ∈ c.y.val, FpOk y
  products : (c.products.val.map (·.val)).sum = c.x.val.length
  le : c.x.val.length ≤ c.y.val.length
  tail : c.tail.val.length = c.y.val.length - c.x.val.length
  tailIs : ∀ k (hk : k < c.tail.val.length), KIs (c.tail.val[k]) (M.x (c.x.val.length + k))
  x : ∀ p (hp : p < c.x.val.length), M.x p = (fpOf c.x.val[p]) • (w * r ^ relOf (c.products.val.map (·.val)) p)
  y : ∀ p (hp : p < c.y.val.length), M.y p = algebraMap Moulin.Fp Kp (fpOf c.y.val[p])
  past : ∀ p, c.y.val.length ≤ p → M.x p = 0 ∧ M.y p = 0
  z : ∃ z0, c.z.val = [z0] ∧ KIs z0 M.z
  size : c.y.val.length < 2 ^ 32

/-- The values of H' of a round: those opened, and at the left-out point the claim z less the sum of the others. -/
def openedOf (R : Fold) (z : Kp) (hv : ℕ → Kp) (n : ℕ) : Kp :=
  if n < R.first then hv n else if n = R.first then z - ∑ m ∈ Ico R.first (R.len - 1), hv m else hv (n - 1)
/-- The sizes of a plan that the folds take. -/
def Sized : Prop := 0 < P.products ∧ P.products ≤ 2 ^ 24
/-- A row of n elements that holds the values v. -/
def KsAre (l : List (extension.Ext field.Fp 8#usize)) (n : ℕ) (v : ℕ → Kp) : Prop :=
  l.length = n ∧ ∀ i (hi : i < l.length), KIs l[i] (v i)

end Refine.Moulin.Eng
