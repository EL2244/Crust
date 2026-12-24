import Aggregate.Inner.Statement.Errors
import Aggregate.Inner.Statement.Machine
import Aggregate.Inner.Statement.Opening
import Aggregate.Outer.Proof.Fields.Points
/-! # Round errors of the inner proof at the three size classes

This module checks the conditions that the inner proof's opening and its arithmetic table state for themselves, at the
parameters of the three size classes (nu = 8, 10 and 12). It takes Q = 2^256 and tests the error terms of these two
parts against the target 2^-218 of section 11 of specs/aggregate-inner-proof.md. It also checks the list sizes of the
opening's two groups, the errors of their samples, and one further round error multiplied by the list size of group 0. The module also proves the
properties of the Cantor map `Fields.cm` that the opening needs. -/
open Aggregate.Iop.Fields


open Finset

namespace Aggregate.Iop.Inner

/-- Recasts the parameters `P` of one size class as the parameters of the inner proof's opening, with `ids₀` and `ids₁` as
the column sets of groups 0 and 1. It copies the two groups, their query counts and the fields `mp₀` and `mp₁`, and
keeps each level's fold, rate, queries, agreement and `mp`. The grinding bits at level `l` are entry `l` of `P.pow`,
or 0 past its end. -/
def Pins.toOpen (P : Pins) (ids₀ ids₁ : Finset ℕ) : Open.Pins :=
  ⟨P.g₀, P.g₁, ids₀, ids₁, P.queries₀, P.queries₁, P.mp₀, P.mp₁,
    P.levels.map fun l => ⟨l.fold, l.rate, l.queries, l.agree, l.mp⟩, fun l => P.pow.getD l 0⟩

instance : DecidableEq Open.Code := fun a b =>
  decidable_of_iff (a.n = b.n ∧ a.rate = b.rate ∧ a.queries = b.queries ∧ a.agree = b.agree ∧
    a.mp = b.mp) (by cases a; cases b; simp)

instance (c : Open.Code) : Decidable c.Ok := by unfold Open.Code.Ok; infer_instance

instance decBoundaries (Q : ℕ) (κ : ℚ) (pow : ℕ → ℕ) : ∀ (l : ℕ) (lvs : List Open.Level)
    (R : Open.Code) (G : Option Open.Code) (before : ℚ),
    Decidable (Open.BoundariesOk Q κ pow l lvs R G before)
  | l, [], R, G, before => by unfold Open.BoundariesOk; infer_instance
  | l, lv :: rest, R, G, before => by
    unfold Open.BoundariesOk
    have := fun c G' b => decBoundaries Q κ pow (l + 1) rest c G' b
    infer_instance

instance (P : Open.Pins) (Q : ℕ) (κ : ℚ) : Decidable (P.Ok Q κ) := by
  unfold Open.Pins.Ok; infer_instance

theorem open_empty : [pins8, pins10, pins12].all
    (fun P => decide ((P.toOpen ∅ ∅).Ok (2 ^ 256) (1 / 2 ^ 218))) = true := by decide +kernel

theorem open_ok {P : Pins} (hP : P ∈ [pins8, pins10, pins12]) {ids₀ ids₁ : Finset ℕ}
    (h₀ : ids₀ ⊆ range (2 ^ P.g₀.kappa)) (h₁ : ids₁ ⊆ range (2 ^ P.g₁.kappa)) :
    (P.toOpen ids₀ ids₁).Ok (2 ^ 256) (1 / 2 ^ 218) :=
  ⟨h₀, h₁, (of_decide_eq_true (List.all_eq_true.1 open_empty P hP)).2.2⟩

theorem cantor_ok : Open.Cantor cm :=
  ⟨cm_injOn.mono (Set.Iio_subset_Iio (by norm_num)),
    fun _ hx => sb_cm (lt_trans hx (by norm_num))⟩

/-- `machineLines P` holds when the arithmetic table's numeric tests and error bounds hold at the sizes of the size class
`P`. It requires `P.width` to be at least 2^56, at least 4 * 2^n * (2^23 - 1) * (2^23 + 31), and at least 2^23 - 1 + q
* (2^KB - 1) + 4 * 2^n * (2^23 - 1) * 2^13, where q is `prime 0`. It also requires that (`P.width` + 2^23 + 2 * 2^n +
38 + 2^(lclear + 1) + 2^(lr + 1)) / 2^256, times the pass chance of the grinding value `P.gR0`, be at most 2^-218.
Finally it requires that 2^22 / 2^256 be at most 2^-218. -/
def machineLines (P : Pins) : Prop :=
  2 ^ 56 ≤ P.width ∧ 4 * 2 ^ P.n * (2 ^ 23 - 1) * (2 ^ 23 + 31) ≤ P.width ∧
    2 ^ 23 - 1 + prime 0 * (2 ^ P.kb - 1) + 4 * 2 ^ P.n * (2 ^ 23 - 1) * 2 ^ 13 ≤ P.width ∧
    ((P.width + 2 ^ 23 + 2 * 2 ^ P.n + 38 + 2 ^ (P.lclear + 1) + 2 ^ (P.lr + 1) : ℕ) : ℚ) /
      ((2 ^ 256 : ℕ) : ℚ) * pass P.gR0 ≤ 1 / 2 ^ 218 ∧
    (2 ^ 22 : ℚ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 218

instance (P : Pins) : Decidable (machineLines P) := by unfold machineLines; infer_instance

theorem machine_numbers :
    [pins8, pins10, pins12].all (fun P => decide (machineLines P)) = true := by decide +kernel

theorem machine_ok {K : Type} [Field K] [Algebra (ZMod 2) K] {P : Pins}
    (hP : P ∈ [pins8, pins10, pins12]) (M : Rm K) (hn : M.n = P.n) (hkb : M.KB = P.kb)
    (hg : M.grind = P.gR0) (hlr : M.lr = P.lr) (hlc : M.lclear = P.lclear) (hck : M.lck = 2) :
    M.Lines (2 ^ 256) P.width (1 / 2 ^ 218) := by
  have h : machineLines P := of_decide_eq_true (List.all_eq_true.1 machine_numbers P hP)
  rw [Rm.Lines, hn, hkb, hg, hlr, hlc, hck]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by norm_num⟩

theorem list_numbers : [pins8, pins10, pins12].all (fun P => decide (
    (P.L₀.choose 2 : ℚ) * (P.g₀.logMsg + P.g₀.kappa + 6 : ℕ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 218 ∧
    (P.L₁.choose 2 : ℚ) * (P.g₁.logMsg + P.g₁.kappa + 6 : ℕ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 218 ∧
    0 ≤ Pins.otherOne (2 ^ 256) ∧ P.L₀ * Pins.otherOne (2 ^ 256) ≤ 1 / 2 ^ 218 ∧
    P.L₀ = listBound (2 ^ (P.g₀.logMsg + P.g₀.rate)) (2 ^ P.g₀.logMsg - 1) (P.g₀.agree + 1) ∧
    P.L₁ = listBound (2 ^ (P.g₁.logMsg + P.g₁.rate)) (2 ^ P.g₁.logMsg - 1) (P.g₁.agree + 1))) =
    true := by decide +kernel

end Aggregate.Iop.Inner
