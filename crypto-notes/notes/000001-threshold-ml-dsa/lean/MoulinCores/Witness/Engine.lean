import MoulinCores.Proof.Lift.Block
import MoulinCores.Proof.Lift.Rank
import MoulinCores.Proof.Rate.Plan
import MoulinCores.Witness.Rows

/-! # Two real rows with the engine's rule

The matrices are those of code/calc/variants/_cores_matrices.txt with five lines on 25 dealers for `f = 12` and six lines on 21 dealers for `f = 8`.
The chains are those that `network` in _cores.py finds, with 33 and 28 additions. Both rows take `b = 19` and two groups of three middle digits. -/
noncomputable section
namespace MoulinCores.Witness
open Common Finset

/-- A block of 768 places has 154 groups. -/
def seatTwelve : Place ↪ Fin 308 × Fin 5 :=
  ⟨fun i => (⟨i.val / 768 * 154 + i.val % 768 % 154, by have := i.2; omega⟩, ⟨i.val % 768 / 154, by omega⟩), fun i j h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
/-- A block of 45 or 46 places has eight groups. -/
def seatEight : Place ↪ Fin 272 × Fin 6 :=
  ⟨fun i => (⟨(slotAt i).val * 8 + i.val % 768 / 17 % 8, by have := (slotAt i).2; omega⟩, ⟨i.val % 768 / 17 / 8, by omega⟩), fun i j h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq, slotAt] at h; exact Fin.ext (by omega)⟩
/-- The engine for `f = 12`. -/
@[reducible] def twelve : Engine where
  f := 12
  b := 19
  dealers := 25
  lines := 5
  groups := 308
  inner := [[(0, 1), (1, 1)], [(4, 1), (5, 1)], [(6, 1), (7, 1), (8, 1)], [(9, 1), (10, 1)], [(11, 1), (12, 1)], [(13, 1), (14, 1), (15, 1)],
    [(16, 1), (17, 1)], [(19, 1), (20, 1)], [(21, 1), (22, 1)], [(23, 1), (24, 1)], [(29, 1), (32, 1)], [(18, 1), (35, 1)], [(31, 1), (34, 1)],
    [(27, 1), (33, -1)], [(26, 1), (30, -1)]]
  last := ![[(30, 1), (33, 1), (36, 1), (37, 1)], [(27, 1), (28, 1), (29, -1), (31, -1), (39, 1)], [(2, 1), (3, 1), (28, 1), (36, -1), (37, 1)],
    [(25, 1), (3, 1), (36, 1), (38, 1)], [(35, 1), (38, -1), (39, 1)]]
  seat := seatTwelve
  cuts := [3, 3]
/-- The engine for `f = 8`. -/
@[reducible] def eight : Engine where
  f := 8
  b := 19
  dealers := 21
  lines := 6
  groups := 272
  inner := [[(1, 1), (2, 1), (3, 1)], [(4, 1), (5, 1)], [(9, 1), (10, 1), (11, 1)], [(12, 1), (13, 1)], [(14, 1), (15, 1)], [(16, 1), (17, 1)],
    [(19, 1), (20, 1)], [(22, 1), (7, -1)], [(18, 1), (27, 1)], [(24, 1), (26, 1)], [(6, 1), (28, 1)], [(25, 1), (30, 1)], [(24, 1), (29, -1)],
    [(8, 1), (33, -1)]]
  last := ![[(23, 1), (29, 1), (32, 1)], [(7, 1), (23, -1), (34, 1)], [(31, 1), (32, 1)], [(21, 1), (30, 1), (31, -1)], [(21, -1), (28, -1), (34, -1)],
    [(0, 1), (26, 2), (27, 1), (31, 1)]]
  seat := seatEight
  cuts := [3, 3]

/-- The printed columns, by kind. -/
def columnsTwelve : List (List ℤ) := [[0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 1, 1, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, -1], [0, 1, 1, 0, 0], [1, -1, -1, 1, 1], [1, -1, 0, 0, -1],
    [1, -1, 1, 0, 0], [1, 0, -1, 1, 0], [1, 0, -1, 1, 1], [1, 0, 0, -1, 1], [1, 0, 1, 0, 0]]
def columnsEight : List (List ℤ) := [[0, 0, 0, 0, 0, 1], [0, 0, 0, 1, -1, 0], [0, 0, 1, -1, -1, 1], [0, 0, 1, -1, 0, 1], [0, 1, -1, 1, 1, -1], [0, 1, 0, 0, -1, 0], [1, -1, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 0], [1, 0, 1, 0, 0, 0], [1, 0, 1, 1, 0, 2], [1, 1, 0, 0, -1, 0], [1, 1, 0, 0, -1, 1]]
/-- The kind of each dealer's column. -/
def kindTwelve : List ℕ := [0, 0, 1, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 12]
def kindEight : List ℕ := [0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 11]
def minorsTwelve : List (List ℕ) := [[1, 2, 4, 7, 9], [0, 1, 3, 5, 9], [1, 2, 6, 8, 10], [1, 2, 3, 11, 12], [0, 1, 6, 9, 11], [1, 2, 5, 10, 12], [0, 2, 3, 4, 9], [0, 2, 5, 7, 9],
    [0, 3, 6, 8, 12], [0, 5, 8, 10, 11], [1, 4, 8, 9, 12], [1, 7, 8, 9, 12], [1, 2, 5, 8, 11], [2, 3, 6, 7, 9], [2, 4, 5, 6, 9], [3, 5, 6, 10, 11],
    [1, 2, 3, 4, 6], [1, 2, 3, 6, 7], [1, 3, 4, 9, 10], [1, 3, 7, 9, 10], [2, 4, 8, 9, 10], [2, 7, 8, 9, 10], [2, 4, 9, 11, 12], [2, 7, 9, 11, 12],
    [0, 3, 5, 10, 12], [0, 6, 10, 11, 12], [1, 4, 5, 6, 9], [1, 5, 6, 7, 9], [3, 5, 8, 11, 12], [1, 2, 4, 8, 12], [1, 2, 7, 8, 12], [0, 1, 8, 9, 10],
    [0, 5, 6, 8, 12], [0, 1, 4, 5, 11], [0, 3, 4, 5, 7], [0, 3, 5, 6, 8], [0, 3, 7, 8, 11], [0, 4, 6, 7, 8], [0, 4, 7, 10, 11], [3, 4, 6, 7, 10],
    [3, 4, 7, 8, 12], [3, 6, 8, 10, 11], [4, 5, 6, 7, 11], [4, 5, 7, 8, 10], [0, 1, 4, 10, 12], [0, 1, 5, 7, 10], [0, 1, 7, 11, 12], [0, 4, 5, 7, 12],
    [0, 6, 7, 10, 12], [3, 4, 7, 11, 12], [4, 7, 8, 11, 12], [0, 1, 3, 4, 8], [0, 2, 3, 7, 10], [0, 2, 4, 5, 10], [0, 2, 4, 6, 11], [1, 2, 6, 7, 11],
    [1, 3, 6, 9, 12], [1, 4, 6, 7, 12], [2, 3, 4, 10, 11], [2, 4, 6, 7, 12], [3, 4, 5, 8, 11], [3, 5, 7, 10, 11], [4, 5, 7, 10, 12], [4, 6, 7, 9, 12],
    [4, 6, 10, 11, 12], [5, 7, 8, 9, 11], [0, 2, 4, 7, 8], [0, 3, 4, 6, 7], [0, 3, 4, 8, 10], [0, 3, 4, 11, 12], [0, 4, 5, 6, 10], [0, 4, 7, 8, 9],
    [0, 8, 10, 11, 12], [1, 3, 4, 5, 7], [1, 4, 7, 8, 11], [2, 3, 4, 5, 7], [3, 4, 5, 6, 12], [3, 4, 5, 7, 9], [3, 4, 6, 7, 8], [3, 5, 6, 8, 10],
    [4, 6, 7, 8, 10], [4, 7, 9, 10, 11], [5, 6, 7, 8, 12], [5, 6, 8, 10, 11], [0, 3, 4, 7, 12], [0, 3, 5, 7, 12], [0, 4, 5, 8, 11], [0, 4, 7, 9, 10],
    [0, 4, 7, 9, 11], [0, 6, 7, 8, 11], [1, 2, 4, 5, 6], [1, 3, 4, 7, 10], [1, 5, 9, 11, 12], [1, 6, 8, 9, 11], [2, 3, 4, 9, 12], [2, 4, 5, 7, 11],
    [2, 4, 7, 10, 12], [3, 6, 7, 11, 12], [3, 7, 8, 10, 12], [4, 5, 8, 10, 12], [0, 1, 4, 6, 7], [0, 1, 4, 7, 8], [0, 2, 5, 6, 7], [0, 3, 4, 6, 11],
    [0, 3, 6, 7, 10], [0, 4, 6, 8, 12], [0, 5, 7, 8, 10], [0, 5, 7, 11, 12], [1, 2, 3, 5, 7], [1, 4, 7, 10, 11], [2, 3, 4, 7, 11], [2, 4, 6, 7, 10],
    [2, 5, 7, 9, 10], [2, 7, 8, 9, 12], [2, 7, 8, 10, 11], [3, 4, 7, 8, 10], [4, 5, 6, 7, 8], [4, 5, 7, 8, 12], [4, 7, 8, 10, 12], [6, 7, 10, 11, 12],
    [0, 1, 3, 5, 12], [0, 2, 6, 9, 10], [0, 4, 5, 8, 12], [0, 4, 5, 10, 11], [0, 4, 6, 11, 12], [0, 4, 8, 10, 11], [1, 3, 4, 7, 11], [1, 4, 5, 8, 10],
    [2, 4, 6, 8, 11], [3, 4, 6, 8, 12], [3, 4, 7, 9, 11], [3, 4, 10, 11, 12], [3, 5, 6, 7, 11], [4, 5, 6, 7, 9], [4, 5, 7, 11, 12], [0, 1, 3, 6, 7],
    [0, 2, 3, 5, 6], [0, 2, 4, 7, 11], [0, 3, 4, 6, 12], [0, 3, 5, 6, 9], [0, 3, 7, 10, 11], [0, 5, 6, 7, 10], [1, 4, 5, 6, 7], [3, 4, 7, 9, 10],
    [3, 5, 6, 7, 10], [4, 5, 6, 8, 11], [4, 6, 7, 8, 9], [5, 7, 8, 10, 11]]
def minorsEight : List (List ℕ) := [[0, 2, 3, 4, 7, 10], [0, 3, 4, 5, 8, 9], [0, 1, 2, 3, 5, 7], [0, 1, 2, 4, 5, 10], [0, 1, 3, 8, 9, 10], [0, 2, 4, 5, 6, 7], [0, 3, 5, 6, 7, 10],
    [0, 4, 6, 8, 9, 10], [1, 3, 4, 5, 8, 10], [0, 2, 7, 8, 9, 11], [3, 4, 5, 6, 7, 11], [3, 5, 6, 8, 9, 10], [0, 1, 2, 3, 4, 11], [0, 1, 3, 4, 6, 9],
    [0, 1, 3, 4, 7, 11], [0, 1, 3, 5, 6, 11], [0, 2, 3, 6, 8, 11], [0, 2, 4, 6, 9, 11], [1, 2, 3, 5, 10, 11], [1, 4, 5, 7, 9, 10], [0, 1, 2, 3, 6, 10],
    [0, 1, 2, 4, 6, 10], [0, 1, 2, 5, 6, 10], [0, 1, 2, 7, 8, 9], [0, 1, 2, 7, 8, 11], [0, 1, 2, 7, 9, 11], [0, 1, 2, 8, 9, 11], [0, 1, 4, 5, 6, 8],
    [0, 1, 7, 8, 9, 11], [0, 2, 6, 7, 8, 9], [0, 4, 6, 7, 8, 11], [1, 3, 4, 5, 6, 8], [1, 3, 4, 6, 7, 10], [1, 3, 5, 6, 7, 10], [1, 4, 5, 6, 8, 10],
    [1, 5, 7, 8, 10, 11], [2, 3, 4, 7, 8, 9], [2, 3, 5, 6, 9, 11], [2, 4, 5, 6, 8, 11], [2, 5, 7, 8, 9, 10], [2, 6, 7, 8, 10, 11], [2, 6, 7, 9, 10, 11],
    [2, 6, 8, 9, 10, 11], [3, 6, 7, 8, 9, 11], [0, 1, 3, 5, 6, 8], [0, 1, 3, 6, 7, 10], [0, 1, 4, 5, 6, 9], [0, 1, 4, 6, 7, 10], [0, 1, 5, 6, 7, 10],
    [1, 2, 3, 5, 6, 9], [1, 2, 3, 7, 8, 11], [1, 2, 3, 7, 9, 11], [1, 2, 3, 8, 9, 11], [1, 2, 4, 5, 6, 11], [1, 3, 4, 6, 8, 10], [1, 3, 6, 9, 10, 11],
    [1, 3, 7, 8, 9, 11], [1, 4, 5, 8, 9, 11], [2, 3, 5, 6, 7, 8], [2, 4, 5, 6, 7, 9], [4, 6, 7, 9, 10, 11], [5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 6],
    [0, 1, 3, 6, 8, 11], [0, 1, 5, 6, 8, 10], [0, 2, 5, 6, 7, 11], [1, 2, 3, 7, 8, 9], [1, 2, 4, 5, 6, 7], [1, 2, 4, 5, 7, 9], [1, 2, 4, 6, 9, 10],
    [1, 2, 4, 7, 8, 10], [1, 2, 4, 9, 10, 11], [1, 2, 5, 9, 10, 11], [1, 3, 4, 5, 6, 9], [1, 3, 5, 6, 8, 10], [1, 4, 5, 6, 7, 11], [1, 4, 6, 9, 10, 11],
    [2, 3, 4, 6, 7, 11], [2, 6, 7, 8, 9, 10], [0, 1, 2, 6, 7, 8], [0, 1, 2, 6, 7, 9], [0, 1, 2, 6, 7, 11], [0, 1, 2, 6, 8, 9], [0, 1, 2, 6, 8, 11],
    [0, 1, 2, 6, 9, 11], [0, 1, 3, 4, 6, 7], [0, 1, 3, 5, 6, 7], [0, 1, 3, 5, 7, 10], [0, 1, 4, 6, 8, 10], [0, 1, 5, 6, 9, 10], [0, 1, 6, 7, 8, 9],
    [0, 1, 6, 7, 8, 11], [0, 1, 6, 7, 9, 11], [0, 1, 6, 8, 9, 11], [0, 2, 3, 6, 7, 9], [0, 2, 5, 6, 8, 9], [0, 6, 7, 8, 9, 10], [1, 2, 3, 4, 6, 11],
    [1, 2, 3, 6, 7, 8], [1, 2, 3, 6, 7, 9], [1, 2, 3, 6, 7, 11], [1, 2, 3, 6, 8, 9], [1, 2, 3, 6, 8, 11], [1, 2, 3, 6, 9, 11], [1, 2, 4, 5, 7, 11],
    [1, 2, 4, 6, 7, 8], [1, 2, 4, 6, 7, 9], [1, 2, 4, 6, 7, 11], [1, 2, 4, 6, 8, 9], [1, 2, 4, 6, 8, 11], [1, 2, 4, 6, 9, 11], [1, 2, 5, 6, 7, 8],
    [1, 2, 5, 6, 7, 9], [1, 2, 5, 6, 7, 11], [1, 2, 5, 6, 8, 9], [1, 2, 5, 6, 8, 11], [1, 2, 5, 6, 9, 11], [1, 2, 6, 7, 8, 9], [1, 2, 6, 7, 8, 10],
    [1, 2, 6, 7, 8, 11], [1, 2, 6, 7, 9, 10], [1, 2, 6, 7, 9, 11], [1, 2, 6, 7, 10, 11], [1, 2, 6, 8, 9, 10], [1, 2, 6, 8, 9, 11], [1, 2, 6, 8, 10, 11],
    [1, 2, 6, 9, 10, 11], [1, 2, 7, 8, 9, 11], [1, 3, 6, 7, 8, 9], [1, 3, 6, 7, 8, 11], [1, 3, 6, 7, 9, 11], [1, 3, 6, 8, 9, 11], [1, 4, 6, 7, 8, 9],
    [1, 4, 6, 7, 8, 11], [1, 4, 6, 7, 9, 11], [1, 4, 6, 8, 9, 11], [1, 4, 7, 8, 9, 10], [1, 5, 6, 7, 8, 9], [1, 5, 6, 7, 8, 11], [1, 5, 6, 7, 9, 11],
    [1, 5, 6, 8, 9, 11], [1, 6, 7, 8, 9, 10], [1, 6, 7, 8, 9, 11], [1, 6, 7, 8, 10, 11], [1, 6, 7, 9, 10, 11], [1, 6, 8, 9, 10, 11], [2, 3, 4, 6, 8, 9],
    [2, 6, 7, 8, 9, 11]]

/-- The matrix of the chain has these columns. -/
def Forms (e : Engine) (columns : List (List ℤ)) (kind : List ℕ) : Prop := ∀ l p, e.matrix l p = (columns.getD (kind.getD p 0) []).getD l 0
instance (e c k) : Decidable (Forms e c k) := 
  @Nat.decidableForallFin _ _ fun _ => @Nat.decidableForallFin _ _ fun _ => Int.decEq _ _
/-- **The chains form the printed matrices,** with 33 and 28 additions. -/
theorem chains_form : Forms twelve columnsTwelve kindTwelve ∧ Forms eight columnsEight kindEight ∧
    ∀ e ∈ [(twelve, 33), (eight, 28)], (e.1.inner.map (·.length - 1)).sum + ∑ l, ((e.1.last l).length - 1) = e.2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  decide +kernel

/-- **The ranges of the lines,** as pairs `(κ'⁻, κ'⁺)`. -/
theorem ranges : (List.ofFn fun l => (twelve.below l, twelve.above l)) = [(30, 209), (88, 151), (89, 133), (44, 178), (105, 134)] ∧
    (List.ofFn fun l => (eight.below l, eight.above l)) = [(28, 177), (86, 85), (26, 145), (72, 116), (132, 73), (27, 161)] := by
  decide +kernel

theorem twelve_short (l) : twelve.below l + twelve.above l ≤ 240 := by revert l; decide +kernel
theorem eight_short (l) : eight.below l + eight.above l ≤ 206 := by revert l; decide +kernel

/-- **Both engines meet the premises.** The matrices keep their rank after any 12 or 8 columns are removed. -/
theorem engines_ok : twelve.Ok 11 10 ∧ eight.Ok 11 10 :=
  ⟨⟨by decide, Lift.rank_of_check twelve 13 (kindTwelve.getD · 0) (fun κ l => (columnsTwelve.getD κ []).getD l 0) (kindTwelve.count ·) minorsTwelve
      chains_form.1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun l => by have := twelve_short l; have : q = 8380417 := rfl; omega⟩,
   ⟨by decide, Lift.rank_of_check eight 12 (kindEight.getD · 0) (fun κ l => (columnsEight.getD κ []).getD l 0) (kindEight.count ·) minorsEight
      chains_form.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun l => by have := eight_short l; have : q = 8380417 := rfl; omega⟩⟩

/-- **Both rows are in bounds with the engine's rule.** Each engine serves its row, the cut is that of the claim on the rate, and no window is empty. -/
theorem engine_rows : ∀ x ∈ [(twelve, alone), (eight, inRuns)], let p := x.1.onto x.2
    p.Ok ∧ p.Priced ∧ x.1.Serves x.2 ∧ ∀ i, ∃ v, p.Inside i v := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have v : (4000000 : Fq).val = 4000000 := by decide +kernel
  refine ⟨⟨Lift.onto_ok engines_ok.1 alone_ok, ⟨rfl, rfl, Rate.least_priced rfl, fun i => (twelve_short _).trans (by norm_num)⟩, ⟨le_rfl, le_rfl,
      fun i j h => ?_⟩, fun i => ⟨4000000, ?_⟩⟩,
    Lift.onto_ok engines_ok.2 inRuns_ok, ⟨rfl, rfl, Rate.least_priced rfl, fun i => (eight_short _).trans (by norm_num)⟩, ⟨le_rfl, by decide,
      fun i j h => ?_⟩, fun i => ⟨4000000, ?_⟩⟩
  · have : i.val / 768 * 154 + i.val % 768 % 154 = j.val / 768 * 154 + j.val % 768 % 154 := congrArg Fin.val h
    have := i.2; have := j.2
    exact if_congr (by omega) rfl rfl
  · have := twelve_short (twelve.seat i).2
    show twelve.above _ + _ ≤ _ ∧ _ + twelve.below _ + _ < 8380417
    rw [v]; omega
  · have : (slotAt i).val * 8 + i.val % 768 / 17 % 8 = (slotAt j).val * 8 + j.val % 768 / 17 % 8 := congrArg Fin.val h
    exact Fin.ext (show (slotAt i).val = (slotAt j).val by omega)
  · have := eight_short (eight.seat i).2
    show eight.above _ + _ ≤ _ ∧ _ + eight.below _ + _ < 8380417
    rw [v]; omega

/-- No integer in the range of the line is `x` modulo `q` and has the arc that the digits give. -/
def Misses (e : Engine) (B : Fin e.dealers → Word) (l : Fin e.lines) (J : ℕ) (x : Fq) : Prop :=
  ∀ n : ℤ, (n : Fq) = x → -(e.below l : ℤ) ≤ n → n < q + e.above l → (n : ZMod 16) ≠ -e.arc 11 10 B l J
theorem misses_of {e : Engine} (ok : e.Ok 11 10) {B l J x} (h : (q : ℤ) + e.above l ≤ e.liftOf 11 10 B l J x) : Misses e B l J x := by
  intro n a b c d
  have := ok.short l
  rw [Lift.liftOf_eq B l J a d (by omega) (by omega)] at h
  omega

/-- **The rule does not always take the plain lift.** With true ties and `J = 0`, one set of bits gives a lift above `q`. -/
theorem lift_wraps : ∃ B, (q : ℤ) ≤ twelve.liftOf 11 10 B 0 0 (twelve.residue B 0) :=
  ⟨fun p => if p.val = 23 then 8388607 else if p.val = 24 then 15 else 0, by decide +kernel⟩
/-- **Control.** With true ties and the odd value `J = 1`, which is off the grid, the lift leaves the range and lies at least 30,000 points above `q`, in the window. -/
theorem off_grid : ∃ B, let x := twelve.residue B 0 + 16 * ((q - 1) / 2 ^ 11 * 1 : ℕ)
    Misses twelve B 0 1 x ∧ (q : ℤ) + 30000 ≤ twelve.liftOf 11 10 B 0 1 x :=
  ⟨fun p => if p.val = 24 then 8360000 else 0, misses_of engines_ok.1 (by decide +kernel), by decide +kernel⟩
/-- **Control.** If one dealer's residue is not the one that its bits give, no lift in range has the arc of the digits. Here all bits are zero, and
the residue of the line is 4,000,009. -/
theorem false_tie : twelve.residue 0 0 = 0 ∧ Misses twelve 0 0 0 4000009 :=
  ⟨by decide +kernel, misses_of engines_ok.1 (by decide +kernel)⟩
/-- **Control.** One more removed column can break the rank: without the 13 columns that its third line reads, the first matrix has a line of zeros. -/
theorem rank_ends : ∃ bad : Finset (Fin twelve.dealers), #bad = 13 ∧ ¬ ∃ c, twelve.Spans bad c := by
  refine ⟨univ.filter (twelve.matrix 2 · ≠ 0), by decide +kernel, fun ⟨c, a, u⟩ => u.ne_zero (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => ?_)⟩
  have := a j
  simp only [mem_filter, mem_univ, true_and, not_not] at this
  simp [Engine.modQ, this]

/-- An engine with one dealer for each place. -/
@[reducible] def lone : Engine where
  f := 0
  b := 19
  dealers := 1
  lines := 1
  groups := 6 * 256
  inner := []
  last _ := [(0, 1)]
  seat := ⟨fun i => (i, 0), fun _ _ h => congrArg Prod.fst h⟩
  cuts := [3, 3]
/-- **Control.** The engine with one dealer for each place keeps the row 13 of 25 in bounds and does not serve it. Its dealer knows the residue. -/
theorem one_dealer : lone.Ok 11 10 ∧ (lone.onto alone).Ok ∧ ¬ lone.Serves alone ∧ ∀ ω i, lone.residues ω i = tie (ω i 0) := by
  have m : lone.modQ = 1 := by decide +kernel
  have ok : lone.Ok 11 10 := ⟨by decide, fun bad hb => ⟨id, fun l => by simp [card_eq_zero.1 (Nat.le_zero.1 hb)], by rw [m]; simp⟩,
    by decide +kernel⟩
  exact ⟨ok, Lift.onto_ok ok alone_ok, fun h => absurd h.1 (by decide), fun ω i => by
    simp only [Engine.residues, Engine.residue, m, Matrix.one_mulVec]; rfl⟩
/-- **Control.** If two places of one group lie in two blocks, blocks that are drawn apart do not give the places what one batch gives them. -/
theorem group_across (e : Engine) (p : Profile) (ok : e.Ok p.r p.r₂) (v : e.Dealt) {i j : Place} (same : (e.seat i).1 = (e.seat j).1)
    (apart : p.slot i ≠ p.slot j) : (each p.slots fun _ => e.block v).map (e.seen p) ≠ (e.block v).map fun x => e.seen p fun _ => x := by
  intro h
  obtain ⟨c, hc, -⟩ := ok.rank _ (v.few (e.seat i).1)
  let ξ (s : p.Slot) : Fin e.groups → Fin e.dealers → Fq := fun _ _ => if s = p.slot i then 1 else 0
  have : e.seen p (fun s => (e.residues (v.enter (ξ s)), v.enter (ξ s))) ∈ ((e.block v).map fun x => e.seen p fun _ => x).support := by
    rw [← h, Lift.each_block, PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨ξ, PMF.mem_support_uniformOfFintype _, rfl⟩
  obtain ⟨x, -, hx⟩ := (PMF.mem_support_map_iff ..).1 this
  have a := congrFun (congrArg Prod.snd (congrFun hx i)) (c (e.seat i).2)
  have b := congrFun (congrArg Prod.snd (congrFun hx j)) (c (e.seat i).2)
  simp only [Engine.seen, Engine.Dealt.enter, ← same, if_neg (hc _), ξ, if_pos rfl, if_neg apart.symm] at a b
  have := (encodes.1 1).1.symm.trans ((congrArg tie (a.symm.trans b)).trans (encodes.1 0).1)
  exact absurd this (by decide +kernel)

end MoulinCores.Witness
