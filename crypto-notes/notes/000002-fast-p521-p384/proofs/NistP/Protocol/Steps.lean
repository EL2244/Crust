import NistP.Protocol.StepsExec
import NistP.Protocol.Columns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# A checked plan computes the sum

Interleaved double-and-add (Straus 1964; Gallant, Lambert and Vanstone 2001; Möller, "Algorithms for multi-exponentiation", SAC 2001)
over a list of steps that nothing but a check vouches for.
-/
namespace NistP.Vartime
open Finset

variable {A : Type*} [AddCommGroup A]

section General
variable {ι : Type*}

/-- A chain of steps "double `d` times, then add `Σ_j c_j P_j`", run on points. An operand may be a
combination of several points (joint digits, columns, tables of signs). -/
def chain (s : Finset ι) (P : ι → A) (acc : A) (steps : List (ℕ × (ι → ℤ))) : A :=
  steps.foldl (fun a st => (2 : ℤ) ^ st.1 • a + ∑ j ∈ s, st.2 j • P j) acc

/-- The same chain, run on the coefficient of the point `j`. -/
def chainCoeff (j : ι) (c : ℤ) (steps : List (ℕ × (ι → ℤ))) : ℤ :=
  steps.foldl (fun a st => 2 ^ st.1 * a + st.2 j) c

/-- STATUS: A chain of doublings and additions of integer combinations of points `P_j` gives
`Σ k_j P_j`, where `k_j` is the result of the same chain on the coefficients of `P_j`. So digits
need not be trusted: it is enough to check these integers against the scalars. -/
theorem chain_eq_sum (s : Finset ι) (P : ι → A) (c : ι → ℤ) (steps : List (ℕ × (ι → ℤ))) :
    chain s P (∑ j ∈ s, c j • P j) steps = ∑ j ∈ s, chainCoeff j (c j) steps • P j := by
  induction steps generalizing c with
  | nil => rfl
  | cons st r ih =>
    have : (2 : ℤ) ^ st.1 • ∑ j ∈ s, c j • P j + ∑ j ∈ s, st.2 j • P j
        = ∑ j ∈ s, (2 ^ st.1 * c j + st.2 j) • P j := by
      rw [smul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [add_smul, mul_smul]
    simp only [chain, chainCoeff, List.foldl_cons] at ih ⊢
    rw [this, ih]

end General

/-- The point that a step adds. -/
def Step.operand (P : ℕ → A) (s : Step) : A := s.digit • P s.point

/-- The accumulator after the additions, before the last doublings. -/
def Plan.acc (pl : Plan) (P : ℕ → A) : A :=
  pl.rest.foldl (fun a s => (2 : ℤ) ^ s.dbl • a + s.operand P) (pl.first.operand P)

/-- The result of a plan. -/
def Plan.run (pl : Plan) (P : ℕ → A) : A := (2 : ℤ) ^ pl.last • pl.acc P

theorem Step.operand_eq_sum (P : ℕ → A) (s : Step) {m : ℕ} (h : s.point < m) :
    s.operand P = ∑ j ∈ range m, s.digitFor j • P j := by
  rw [sum_eq_single s.point]
  · simp [digitFor, operand]
  · intro j _ hj; simp [digitFor, hj.symm]
  · intro h'; exact absurd (mem_range.2 h) h'

/-- STATUS: (Horner's rule over steps) If all steps name points below `m`, the result of a plan is
`Σ_{j<m} k_j P_j` with `k_j` the coefficient that the plan gives on integers. -/
theorem Plan.run_eq_sum_coeff (pl : Plan) (P : ℕ → A) {m : ℕ} (h₀ : pl.first.point < m)
    (h : ∀ s ∈ pl.rest, s.point < m) : pl.run P = ∑ j ∈ range m, pl.coeff j • P j := by
  have key : ∀ (r : List Step) (c : ℕ → ℤ), (∀ s ∈ r, s.point < m) →
      r.foldl (fun a s => (2 : ℤ) ^ s.dbl • a + s.operand P) (∑ j ∈ range m, c j • P j) =
      ∑ j ∈ range m, r.foldl (fun a s => 2 ^ s.dbl * a + s.digitFor j) (c j) • P j := by
    intro r
    induction r with
    | nil => intros; rfl
    | cons s r ih =>
      intro c hr
      have : (2 : ℤ) ^ s.dbl • ∑ j ∈ range m, c j • P j + s.operand P
          = ∑ j ∈ range m, (2 ^ s.dbl * c j + s.digitFor j) • P j := by
        rw [s.operand_eq_sum P (hr s (by simp)), smul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [add_smul, mul_smul]
      rw [List.foldl_cons, this, ih _ fun s hs => hr s (by simp [hs])]
      rfl
  rw [run, acc, pl.first.operand_eq_sum P h₀, key _ _ h, smul_sum]
  exact sum_congr rfl fun j _ => by rw [coeff, mul_smul]

/-- The two ways to sum the digits agree if the doublings add up to the top position. -/
theorem Plan.coeffAt_top (pl : Plan) (j : ℕ) : pl.coeffAt pl.top j = pl.coeff j := by
  have key : ∀ (r : List Step) (c : ℤ),
      c * 2 ^ ((r.map (·.dbl)).sum + pl.last) + positionSum j ((r.map (·.dbl)).sum + pl.last) r =
      2 ^ pl.last * r.foldl (fun a s => 2 ^ s.dbl * a + s.digitFor j) c := by
    intro r
    induction r with
    | nil => intro c; simp [positionSum, mul_comm]
    | cons s r ih =>
      intro c
      have e : (List.map (·.dbl) (s :: r)).sum + pl.last - s.dbl
          = (r.map (·.dbl)).sum + pl.last := by simp; omega
      rw [List.foldl_cons, ← ih, positionSum, e, List.map_cons, List.sum_cons, add_assoc s.dbl,
        pow_add]
      ring
  exact key _ _

theorem Step.lt_of_inTable {s : Step} {sizes : List ℕ} (h : s.inTable sizes) :
    s.point < sizes.length ∧ s.index < sizes.getD s.point 0 := by
  have h' : s.index < sizes.getD s.point 0 := by simpa [inTable] using h
  refine ⟨?_, h'⟩
  by_contra hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h'
  simp at h'

/-- STATUS: If the check accepts a plan for the scalars `k_0, …, k_{m-1}`, then every step names an
entry within its table and the plan computes `Σ k_j P_j`, whoever made the plan. -/
theorem Plan.run_eq_of_check {pl : Plan} {T : ℕ} {sizes : List ℕ} {ks : List ℤ}
    (h : pl.check T sizes ks) (P : ℕ → A) :
    (∀ s ∈ pl.first :: pl.rest, s.point < ks.length ∧ s.index < sizes.getD s.point 0) ∧
    pl.run P = ∑ j ∈ range ks.length, ks.getD j 0 • P j := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hl, h₀⟩, hr⟩, hT⟩, hk⟩ := h
  have hall : ∀ s ∈ pl.first :: pl.rest, s.point < ks.length ∧ s.index < sizes.getD s.point 0 := by
    intro s hs
    rw [← hl]
    rcases List.mem_cons.1 hs with rfl | hs
    · exact Step.lt_of_inTable h₀
    · exact Step.lt_of_inTable (hr s hs)
  refine ⟨hall, ?_⟩
  rw [pl.run_eq_sum_coeff P (hall _ (by simp)).1 fun s hs => (hall s (by simp [hs])).1]
  exact sum_congr rfl fun j hj => by rw [← hk j (mem_range.1 hj), ← hT, coeffAt_top]

/-- STATUS: A checked plan for two scalars `a`, `b` computes `a G + b Q`. -/
theorem Plan.run_two {pl : Plan} {T : ℕ} {sizes : List ℕ} {a b : ℤ} (h : pl.check T sizes [a, b])
    (P : ℕ → A) : pl.run P = a • P 0 + b • P 1 := by
  rw [(run_eq_of_check h P).2]; simp [sum_range_succ]

/-- STATUS: A checked plan for four scalars computes the sum of the four multiples.
The form that half-size verification uses is `runSteps_four`. -/
theorem Plan.run_four {pl : Plan} {T : ℕ} {sizes : List ℕ} {a b c d : ℤ}
    (h : pl.check T sizes [a, b, c, d]) (P : ℕ → A) :
    pl.run P = a • P 0 + b • P 1 + c • P 2 + d • P 3 := by
  rw [(run_eq_of_check h P).2]; simp [sum_range_succ]

/-! ## Steps with positions -/

/-- The point that a step adds, an entry of a table of odd multiples or its negative. -/
def PosStep.operand (P : ℕ → A) (s : PosStep) : A := s.digit • P s.table

/-- Horner's rule from the last step down: start from its operand; before each further step double
for the difference of the positions; at the end double for the lowest position. -/
def runSteps (P : ℕ → A) (steps : List PosStep) : A :=
  (2 : ℤ) ^ (steps.getD 0 default).pos •
    hornerDown (stepGap steps) (fun i => (steps.getD i default).operand P) (steps.length - 1)
      ((steps.getD (steps.length - 1) default).operand P)

private theorem sum_map_eq {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) (d : α) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; rfl

private theorem rising_le : ∀ {l : List PosStep}, rising l → ∀ i, i + 1 < l.length →
    (l.getD i default).pos ≤ (l.getD (i + 1) default).pos
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: r, h, i, hi => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact rising_le h.2 i (by simpa using hi)

private theorem position_stepGap {l : List PosStep} (h : rising l) {i : ℕ} (hi : i < l.length) :
    (l.getD 0 default).pos + position (stepGap l) i = (l.getD i default).pos := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := rising_le h i hi
    have := ih (by omega)
    rw [position, stepGap]; omega

/-- STATUS: If a non-empty list of steps passes the check for the scalars `k_t`, every index is
within its table and Horner's rule over the list gives `Σ k_t P_t`, whoever made the list. -/
theorem runSteps_of_check {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (h : checkSteps sizes ks steps) (hne : steps ≠ []) (P : ℕ → A) :
    (∀ s ∈ steps, s.table < ks.length ∧ s.index < sizes.getD s.table 0) ∧
    runSteps P steps = ∑ t ∈ range ks.length, ks.getD t 0 • P t := by
  simp only [checkSteps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hr⟩, hi⟩, hk⟩ := h
  have hall : ∀ s ∈ steps, s.table < ks.length ∧ s.index < sizes.getD s.table 0 := by
    refine fun s hs => ⟨?_, hi s hs⟩
    by_contra hlt
    have := hi s hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at this
    simp at this
  refine ⟨hall, ?_⟩
  have hlen : steps.length - 1 + 1 = steps.length := by
    have := List.length_pos_iff.2 hne; omega
  rw [runSteps, hornerDown_top (stepGap steps) (fun i => (steps.getD i default).operand P), hlen,
    smul_sum]
  have : ∑ t ∈ range ks.length, ks.getD t 0 • P t
      = ∑ t ∈ range ks.length, tableValue steps t • P t :=
    sum_congr rfl fun t ht => by rw [hk t (mem_range.1 ht)]
  rw [this]
  simp only [tableValue, sum_map_eq _ _ default, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have ht := (hall (steps.getD i default) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp)).1
  rw [← mul_smul, ← pow_add, position_stepGap hr hi, sum_eq_single (steps.getD i default).table]
  · rw [ite_eq_left rfl, PosStep.operand, ← mul_smul, mul_comm]
  · intro t _ hne; rw [ite_eq_right hne.symm, zero_smul]
  · intro h'; exact absurd (mem_range.2 ht) h'

/-- STATUS: The case of four tables: a checked non-empty list gives
`k₀ P₀ + k₁ P₁ + k₂ P₂ + k₃ P₃`. -/
theorem runSteps_four {sizes : List ℕ} {k₀ k₁ k₂ k₃ : ℤ} {steps : List PosStep}
    (h : checkSteps sizes [k₀, k₁, k₂, k₃] steps) (hne : steps ≠ []) (P : ℕ → A) :
    runSteps P steps = k₀ • P 0 + k₁ • P 1 + k₂ • P 2 + k₃ • P 3 := by
  rw [(runSteps_of_check h hne P).2]; simp [sum_range_succ]

namespace StickyOps
variable {S Q : Type*} (o : StickyOps S Q A)

/-- The same loop on an accumulator that starts as `s`; `q i` is the operand of step `i`. -/
def runSteps (steps : List PosStep) (q : ℕ → Q) (s : S) : S :=
  o.dbl^[(steps.getD 0 default).pos] (o.runDown (stepGap steps) q (steps.length - 1) s)

/-- STATUS: Let a non-empty list of steps pass the check, let the accumulator start as the operand
of the last step, and let the loop run without tests for exceptional cases. If `Z ≠ 0` at the end,
the accumulator stands for `Σ k_t P_t`. -/
theorem runSteps_exact {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (h : checkSteps sizes ks steps) (hne : steps ≠ []) (P : ℕ → A) {q : ℕ → Q} {s : S}
    (hq : ∀ i < steps.length - 1, o.relQ (q i) ((steps.getD i default).operand P))
    (hs : o.rel s ((steps.getD (steps.length - 1) default).operand P))
    (hz : ¬ o.zero (o.runSteps steps q s)) :
    o.rel (o.runSteps steps q s) (∑ t ∈ range ks.length, ks.getD t 0 • P t) := by
  rw [← (runSteps_of_check h hne P).2]
  obtain ⟨h1, h2⟩ := o.iterate_dbl _ hz
  exact h2 _ ((o.runDown_exact _ _ hq h1).2 _ hs)

/-- STATUS: The same for a plan with doublings, highest step first. -/
theorem plan_exact {pl : Plan} {T : ℕ} {sizes : List ℕ} {ks : List ℤ} (h : pl.check T sizes ks)
    (P : ℕ → A) {q : Step → Q} {s : S} (hq : ∀ st ∈ pl.rest, o.relQ (q st) (st.operand P))
    (hs : o.rel s (pl.first.operand P))
    (hz : ¬ o.zero (o.dbl^[pl.last] (o.run s (pl.rest.map fun st => (st.dbl, q st))))) :
    o.rel (o.dbl^[pl.last] (o.run s (pl.rest.map fun st => (st.dbl, q st))))
      (∑ j ∈ range ks.length, ks.getD j 0 • P j) := by
  rw [← (Plan.run_eq_of_check h P).2]
  obtain ⟨h1, h2⟩ := o.iterate_dbl _ hz
  have := (o.run_exact (l' := pl.rest.map fun st => (st.dbl, st.operand P))
    (by simpa [List.forall₂_same] using hq) h1).2 _ hs
  rw [List.foldl_map] at this
  exact h2 _ this

end StickyOps

/-- The check of the order cannot be dropped: the same steps with falling positions have the same
digit sums, and the loop gives another result. -/
example : let l : List PosStep := [⟨3, 0, 0, false⟩, ⟨1, 0, 0, false⟩]
    tableValue l 0 = 10 ∧ runSteps (fun _ => (1 : ℤ)) l = 16 := by decide

example : runSteps (fun t => (10 : ℤ) ^ t) ([0x1, 0x201010001, 0x10003].map .ofWord)
    = 26 - 6 * 100 := by decide

end NistP.Vartime
