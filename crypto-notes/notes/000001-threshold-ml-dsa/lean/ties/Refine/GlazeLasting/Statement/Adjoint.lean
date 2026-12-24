import Refine.GlazeLasting.Statement.Ring
import Refine.GlazeLasting.Statement.Code
/-! # What values, slots and weights mean -/
noncomputable section
namespace Refine.GlazeLasting.Ring
open Finset
open Moulin (Fp)

/-- The inner product on the first n places. -/
def pair {R : Type} [CommRing R] [Inhabited R] (n : ℕ) (x y : List R) : R := ∑ m ∈ range n, x[m]! * y[m]!
/-- **adjoint and functional move weights.** Weights g on the coefficients of all ⟨a_j, x⟩ give weights on those of x, and weights w on
slots give weights on coefficients. -/
def Adjoins : Prop :=
  (∀ k A (g x : List ZQ), g.length = 256 * A.length → x.length = 256 * k →
    pair (256 * k) (text.adjoint k A g) x = pair (256 * A.length) g (backward (text.inner k A (forward x)))) ∧
  ∀ c (w v : List Fp), w.length = 256 * c → v.length = 256 * c → pair (256 * c) ((functional w).map Int.cast) v = pair (256 * c) w (slotsOf v)
/-- The products modulo X^256 + 1, element by element. -/
def times {R : Type} [CommRing R] [Inhabited R] (x y : List R) : List R := each x.length fun j u =>
  ∑ s ∈ range 256, x[256 * j + s]! * if s ≤ u then y[256 * j + (u - s)]! else -y[256 * j + (256 + u - s)]!
/-- **Values and slots are those of the ring.** Each list of values has an element, slots and unslot undo one another, and products act value by value. -/
def Meaning : Prop := (∀ i, root i ^ 256 = -1) ∧
  (∀ c (x y : List ZQ), x.length = 256 * c → y.length = 256 * c → forward (backward x) = x ∧ forward (times x y) = List.zipWith (· * ·) (forward x) (forward y)) ∧
  ∀ c (x y : List Fp), x.length = 256 * c → y.length = 256 * c →
    unslot (slotsOf x) = x ∧ slotsOf (unslot x) = x ∧ slotsOf (times x y) = List.zipWith (· * ·) (slotsOf x) (slotsOf y)
open Aeneas Aeneas.Std Aeneas.Std.WP in
/-- **Table::zero** gives rows of zeros. -/
def _root_.Refine.GlazeLasting.Code.Zero : Prop := ∀ [Arith.Laws] (n : Usize), n.val ≤ 2 ^ 24 → glaze_lasting.code.Table.zero n ⦃ t => IsTable t (.replicate n.val 0) ⦄
end Refine.GlazeLasting.Ring
