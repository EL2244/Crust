import Refine.MoulinUnaided.Statement.Core
import MoulinUnaided.Statement.Values
/-! # MAC rows

The code keeps, for each mask m of a row with key Δ, the shares of m and of Δ m, and the public tie of the value that the
mask carries: the value less m. The model keeps shares of the value and of Δ times the value. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- What the code keeps of n rows with w masks each. -/
structure RowsOf (n w : ℕ) where
  (key : Fin n → F) (mask tie : Fin n → Fin w → Fp) (mac : Fin n → Fin w → F)
variable {n w : ℕ}
/-- Row r as the model holds it. The least party, for which first is set, adds each tie to its share of the mask. -/
def RowsOf.held (S : RowsOf n w) (first : Bool) (r : Fin n) : Held (Fin w) :=
  (S.key r, fun k => el (S.mask r k + if first then S.tie r k else 0), fun k => S.mac r k + el (S.tie r k) * S.key r)
/-- The shares of the key and of the products, which a check reads. -/
def RowsOf.share (S : RowsOf n w) (r : Fin n) : RowShare (Fin w) := ((S.held false r).1, (S.held false r).2.2)

structure Stores (R : mac.Rows) (first : Bool) (S : RowsOf n w) : Prop where
  width : R.width.val = w
  one : R.one.val = first.toNat
  ties : Below P R.ties.val (flat S.tie)
  keys : Elts R.keys.val S.key
  masks : Below P R.masks.val (flat S.mask)
  macs : Elts R.macs.val (flat S.mac)
/-- Row r of o opens y₀ r plus the sum of a r k times the value that mask k carries. -/
structure Opens (o : mac.Opening) (first : Bool) (S : RowsOf n w) (a : Fin n → Fin w → F) (y₀ : Fin n → F) : Prop where
  rows : Stores o.rows first S
  factors : Elts o.factors.val (flat a)
  known : Elts o.public.val fun r => y₀ r + ∑ k, a r k * el (S.tie r k)

variable [X : Ext]
/-- Forming an opening from rows, public factors and constants. -/
def Combine : Prop := ∀ (n w : ℕ) R first (S : RowsOf n w) (y₀ : Fin n → F) (c : Slice _), Stores R first S → Elts c.val y₀ →
  (∀ a f, Elts f.val (flat a) → mac.Rows.combine R f c ⦃ o => Opens o first S a y₀ ⦄) ∧
  ∀ h : w ≤ 3, mac.Rows.elements R c ⦃ o => Opens o first S (fun _ k => basis (k.castLE h)) y₀ ⦄
/-- The shares of the opened elements, and the shares of the check value on returned values x, on the claim 0 for all
rows together and for each row alone. -/
def Open : Prop := ∀ (n w : ℕ) o first (S : RowsOf n w) a y₀, Opens o first S a y₀ → 3 * n ≤ Usize.max →
  mac.Opening.shares o ⦃ s => Below P s.val (n := 3 * n)
    (ungroup fun r => (S.held first r).opening ⟨a r, 0⟩ + if first then y₀ r else 0) ⦄ ∧
  (∀ (l : Slice _) (x : Fin (3 * n) → Fp), Below P l.val x →
    mac.Opening.check o l ⦃ δ => Elt δ (∑ r, (S.held first r).check ⟨a r, group x r - y₀ r⟩) ⦄) ∧
  mac.Opening.check_zero o ⦃ δ => Elt δ (∑ r, (S.held first r).check ⟨a r, -y₀ r⟩) ⦄ ∧
  mac.Opening.check_each o ⦃ t => Elts t.val fun r => (S.held first r).check ⟨a r, -y₀ r⟩ ⦄
end Refine.MoulinUnaided
