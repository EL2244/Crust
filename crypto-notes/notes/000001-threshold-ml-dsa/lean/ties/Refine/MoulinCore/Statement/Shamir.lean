import Refine.MoulinCore.Statement.Readings.Shamir
/-! # Claims on interpolation, mixing, code symbols and tests of fit -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin Finset

/-- The values vs at the points ps lie on the polynomial with the coefficients c 0 to c f. -/
def OnCurve {K : Type} [Field K] (ps vs : List K) (f : ℕ) (c : ℕ → K) : Prop :=
  ∀ j < ps.length, vs.getD j 0 = ∑ k ∈ range (f + 1), ps.getD j 0 ^ k * c k
/-- The rows hold n values of each party. If each of the n columns lies on a polynomial of degree at most f, the result
holds good values: for each column its first w coefficients. Else there is no result. -/
def Opened {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (ps rows : List (ZMod m)) (n f w : ℕ)
    (o : Option (alloc.vec.Vec F)) : Prop :=
  o.elim (∃ g < n, ¬ ∃ c, OnCurve ps (colL rows n g) f c) fun v => Goods L v.val ∧ v.val.length = n * w ∧
    ∀ g < n, ∃ c, OnCurve ps (colL rows n g) f c ∧ ∀ r < w, (v.val.map L.val).getD (w * g + r) 0 = c r

/-- In a prime field under the laws of Scalar. The points of a test of fit are distinct, there are more than its degree,
and it reads fewer than 2^32 values. -/
structure Sharing {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) : Prop where
  numbers : ∀ parties, shamir.numbers I parties ⦃ r => Goods L r.val ∧ r.val.map L.val = numL (parties.val.map (·.val)) ⦄
  powers : ∀ x count, L.good x → count.val ≤ 2 ^ 27 → shamir.powers I x count ⦃ r => Goods L r.val ∧ r.val.map L.val = powL (L.val x) count.val ⦄
  lagrange : ∀ (ps : Slice F) x, Goods L ps.val → L.good x →
    shamir.lagrange I ps x ⦃ r => Goods L r.val ∧ r.val.map L.val = lagrL (ps.val.map L.val) (L.val x) ⦄
  mix : ∀ (rows : Slice F) (length : Usize) (weights : Slice (alloc.vec.Vec F)) (out : Slice F) (a : Array Usize 2#usize),
    Goods L rows.val → (∀ w ∈ weights.val, Goods L w.val) → Goods L out.val → rows.val.length / length.val < 2 ^ 26 →
    (∀ g < length.val, ∀ r < weights.val.length, a.val[0]!.val * g + a.val[1]!.val * r ≤ Usize.max) →
    shamir.mix I rows length weights out a ⦃ r => Goods L r.val ∧ r.val.map L.val = mixL (rows.val.map L.val) length.val
      (weights.val.map fun w => w.val.map L.val) (out.val.map L.val) a.val[0]!.val a.val[1]!.val ⦄
  groups : ∀ count degree : Usize, degree.val < Usize.max → shamir.groups count degree ⦃ r => r.val = groupsN count.val degree.val ⦄
  symbols : ∀ (values : Slice F) (parties : Slice U8) (degree : Usize), Goods L values.val → degree.val + 1 < 2 ^ 32 →
    parties.val.length * groupsN values.val.length degree.val ≤ Usize.max → shamir.symbols I values parties degree ⦃ r =>
      Goods L r.val ∧ r.val.map L.val = symbolsL (values.val.map L.val) (numL (parties.val.map (·.val))) degree.val ⦄
  opens : ∀ (parties : Slice U8) (degree : Usize) (rows : Slice F) n, degree.val < parties.val.length →
    (numL (parties.val.map (·.val)) : List (ZMod m)).Nodup → Goods L rows.val → rows.val.length = n * parties.val.length →
    rows.val.length < 2 ^ 32 → rows.val.length * (2 * parties.val.length) ≤ Usize.max →
    (do let fit ← shamir.Fit.at_zero I parties degree; shamir.Fit.open I fit rows) ⦃ o =>
      Opened L (numL (parties.val.map (·.val))) (rows.val.map L.val) n degree.val 1 o ⦄ ∧
    (do let fit ← shamir.Fit.coefficients I parties degree; shamir.Fit.open I fit rows) ⦃ o =>
      Opened L (numL (parties.val.map (·.val))) (rows.val.map L.val) n degree.val (degree.val + 1) o ⦄
end Refine.MoulinCore
