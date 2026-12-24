import MoulinCores.Witness.Engine

/-! # Two rows among 17 holders with the engine's rule

The matrix is that of code/calc/variants/_cores_matrices.txt with five lines on 17 dealers for `f = 8`. The chain is the one that `network` in
_cores.py finds, with 25 additions. It serves the rows 9 of 17 (first kind) and 17 of 17 (second kind), at `b = 19`. -/
noncomputable section
namespace MoulinCores.Witness
open Common Finset

/-- The engine, for any seating of the places. -/
@[reducible] def seventeen (groups : ℕ) (seat : Place ↪ Fin groups × Fin 5) : Engine where
  f := 8
  b := 19
  dealers := 17
  lines := 5
  groups := groups
  inner := [[(5, 1), (6, 1)], [(7, 1), (8, 1)], [(9, 1), (10, 1)], [(11, 1), (12, 1)], [(13, 1), (14, 1)], [(15, 1), (16, 1)], [(2, 1), (20, 1)],
    [(21, 1), (22, 1)], [(17, 1), (23, 1)], [(17, 1), (19, 1)]]
  last := ![[(18, 1), (19, 1), (20, 1), (24, 1)], [(3, 1), (4, 1), (24, 1), (25, 1)], [(22, 1), (23, -1), (26, 1)], [(1, 1), (3, -1), (18, 2), (25, 1)],
    [(0, 1), (1, -1), (2, 1), (21, -1), (26, 1)]]
  seat := seat
  cuts := [3, 3]
/-- A block of 45 or 46 places has ten groups. -/
def seatTen : Place ↪ Fin 340 × Fin 5 :=
  ⟨fun i => (⟨(slotAt i).val * 10 + i.val % 768 / 17 % 10, by have := (slotAt i).2; omega⟩, ⟨i.val % 768 / 17 / 10, by omega⟩), fun i j h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq, slotAt] at h; exact Fin.ext (by omega)⟩
/-- The printed columns, by kind, and the kind of each dealer's column. -/
def columnsSeventeen : List (List ℤ) := [[0, 0, 0, 0, 1], [0, 0, 0, 1, -1], [0, 1, -1, 1, 1], [0, 1, 0, -1, 0], [0, 1, 0, 0, 0], [0, 1, 1, 1, 1], [1, 0, 0, 2, 0], [1, 0, 1, 0, 1],
    [1, 1, -1, 1, 0], [1, 1, 0, 0, -1], [1, 1, 1, 0, 0]]
def kindSeventeen : List ℕ := [0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10]
def minorsSeventeen : List (List ℕ) := [[0, 5, 6, 7, 8], [1, 2, 3, 9, 10], [4, 5, 6, 9, 10], [1, 2, 4, 7, 8], [0, 3, 4, 7, 9], [0, 1, 2, 5, 6], [3, 5, 7, 8, 10], [0, 3, 6, 8, 10],
    [1, 6, 7, 8, 9], [0, 1, 5, 8, 9], [2, 4, 6, 7, 10], [2, 3, 4, 5, 8], [2, 5, 7, 9, 10], [1, 3, 5, 6, 7], [0, 2, 6, 8, 9], [0, 1, 4, 5, 10],
    [0, 4, 8, 9, 10], [1, 2, 6, 8, 10], [3, 4, 6, 8, 9], [0, 1, 7, 9, 10], [2, 3, 5, 6, 9], [0, 2, 3, 7, 10], [0, 2, 5, 8, 10], [1, 3, 4, 6, 10],
    [2, 3, 7, 8, 9], [2, 4, 5, 7, 9], [1, 4, 5, 8, 9], [0, 1, 3, 7, 8], [0, 3, 4, 5, 6], [0, 3, 5, 9, 10], [0, 1, 4, 6, 7], [1, 4, 5, 7, 10],
    [0, 2, 6, 9, 10], [1, 2, 6, 7, 9], [1, 3, 8, 9, 10], [3, 6, 7, 9, 10], [0, 5, 6, 7, 9], [1, 3, 5, 7, 9], [1, 5, 6, 8, 10], [2, 3, 6, 7, 8],
    [4, 5, 6, 7, 8], [4, 7, 8, 9, 10], [0, 4, 5, 7, 8], [0, 5, 6, 7, 10], [0, 6, 7, 8, 10], [1, 2, 5, 7, 8], [1, 5, 6, 9, 10], [2, 3, 5, 6, 10],
    [2, 5, 6, 8, 9], [3, 5, 6, 8, 9], [0, 1, 4, 6, 8], [0, 2, 3, 5, 7], [0, 2, 4, 5, 6], [0, 2, 7, 8, 9], [1, 2, 4, 5, 6], [1, 2, 4, 9, 10],
    [1, 3, 4, 7, 8], [2, 3, 4, 8, 10], [2, 4, 5, 8, 10], [2, 6, 8, 9, 10], [3, 4, 5, 7, 10], [3, 4, 5, 8, 10], [5, 7, 8, 9, 10], [0, 1, 2, 3, 9],
    [0, 1, 2, 7, 10], [0, 1, 3, 5, 6], [0, 1, 6, 9, 10], [0, 3, 5, 8, 9], [0, 3, 6, 7, 9], [0, 4, 6, 7, 8], [0, 5, 6, 8, 9], [1, 2, 3, 5, 8],
    [1, 2, 8, 9, 10], [1, 4, 5, 6, 9], [1, 6, 7, 8, 10], [2, 3, 4, 9, 10], [2, 4, 6, 7, 9], [2, 5, 6, 7, 10], [4, 6, 7, 9, 10], [0, 1, 2, 5, 9],
    [0, 1, 3, 5, 10], [0, 1, 4, 7, 8], [0, 2, 4, 5, 9], [0, 2, 4, 8, 10], [0, 3, 4, 6, 10], [0, 3, 7, 8, 10], [0, 4, 5, 7, 9], [0, 5, 6, 8, 10],
    [0, 5, 7, 8, 10], [1, 2, 6, 8, 9], [1, 3, 4, 7, 9], [1, 6, 8, 9, 10], [2, 3, 8, 9, 10], [3, 4, 5, 7, 9], [3, 6, 7, 8, 10], [0, 1, 2, 6, 7],
    [0, 1, 3, 6, 7], [0, 1, 3, 6, 8], [0, 2, 3, 5, 6], [0, 2, 4, 5, 7], [0, 2, 4, 7, 9], [0, 5, 6, 9, 10], [0, 5, 7, 8, 9], [0, 5, 7, 9, 10],
    [0, 5, 8, 9, 10], [0, 6, 7, 8, 9], [0, 6, 7, 9, 10], [0, 6, 8, 9, 10], [0, 7, 8, 9, 10], [1, 2, 3, 5, 7], [1, 2, 3, 6, 7], [1, 2, 3, 7, 8],
    [1, 3, 4, 5, 6], [1, 3, 4, 5, 9], [1, 5, 6, 7, 8], [1, 5, 6, 7, 9], [1, 5, 6, 7, 10], [1, 5, 6, 8, 9], [1, 5, 7, 8, 9], [1, 5, 7, 8, 10],
    [1, 5, 7, 9, 10], [1, 5, 8, 9, 10], [1, 6, 7, 9, 10], [1, 7, 8, 9, 10], [2, 3, 4, 5, 6], [2, 5, 6, 7, 8], [2, 5, 6, 7, 9], [2, 5, 6, 8, 10],
    [2, 5, 6, 9, 10], [2, 5, 7, 8, 9], [2, 5, 7, 8, 10], [2, 5, 8, 9, 10], [2, 6, 7, 8, 9], [2, 6, 7, 8, 10], [2, 6, 7, 9, 10], [2, 7, 8, 9, 10],
    [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 8, 10], [3, 5, 6, 9, 10], [3, 5, 7, 8, 9], [3, 5, 7, 9, 10], [3, 5, 8, 9, 10],
    [3, 6, 7, 8, 9], [3, 6, 8, 9, 10], [3, 7, 8, 9, 10], [4, 5, 6, 7, 9], [4, 5, 6, 7, 10], [4, 5, 6, 8, 9], [4, 5, 6, 8, 10], [4, 5, 7, 8, 9],
    [4, 5, 7, 8, 10], [4, 5, 7, 9, 10], [4, 5, 8, 9, 10], [4, 6, 7, 8, 9], [4, 6, 7, 8, 10], [4, 6, 8, 9, 10], [5, 6, 7, 8, 9], [5, 6, 7, 8, 10],
    [5, 6, 7, 9, 10], [5, 6, 8, 9, 10], [6, 7, 8, 9, 10]]

/-- **The chain forms the printed matrix** with 25 additions, has the listed ranges `(κ'⁻, κ'⁺)`, and keeps its rank after any 8 columns are removed. -/
theorem seventeen_ok (groups seat) : let e := seventeen groups seat
    Forms e columnsSeventeen kindSeventeen ∧ (e.inner.map (·.length - 1)).sum + ∑ l, ((e.last l).length - 1) = 25 ∧
    (List.ofFn fun l => (e.below l, e.above l)) = [(26, 145), (27, 161), (55, 99), (27, 161), (39, 115)] ∧ e.Ok 11 10 := by
  let e := seventeen 308 seatTwelve
  have forms : Forms e columnsSeventeen kindSeventeen := by decide +kernel
  have adds : (e.inner.map (·.length - 1)).sum + ∑ l, ((e.last l).length - 1) = 25 := by decide +kernel
  have ranges : (List.ofFn fun l => (e.below l, e.above l)) = [(26, 145), (27, 161), (55, 99), (27, 161), (39, 115)] := by decide +kernel
  have short : ∀ l, e.below l ≤ q ∧ e.above l ≤ q := by decide +kernel
  have rank := Lift.rank_of_check e 11 (kindSeventeen.getD · 0) (fun κ l => (columnsSeventeen.getD κ []).getD l 0) (kindSeventeen.count ·)
    minorsSeventeen forms (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨forms, adds, ranges, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩, rank, short⟩
theorem seventeen_short (groups seat l) : (seventeen groups seat).below l + (seventeen groups seat).above l ≤ 188 :=
  (by decide +kernel : ∀ l, (seventeen 308 seatTwelve).below l + (seventeen 308 seatTwelve).above l ≤ 188) l

/-- A row among 17 holders beside 8, with two stages. -/
@[reducible] def among (T k slots : ℕ) (slot : Place → Fin slots) (stage : Fin slots → ℕ)
    (openers : {S : Finset (Fin 17) // #S = T} → Fin slots → Finset (Fin 17)) : Profile :=
  { alone with
    N := 17, f := 8, T := T, k := k, slots := slots, dev := deviation k (max 1 (T - 8)), Crew := {S : Finset (Fin 17) // #S = T}
    signers := (·.1), slot := slot, stage := stage, openers := openers }
/-- 9 of 17 sign alone beside 8. -/
@[reducible] def nineAlone : Profile := among 9 320 2 alone.slot (·.val) fun S _ => S.1
/-- All 17 sign beside 8, and runs of nine open the blocks. -/
@[reducible] def allInRuns : Profile := among 17 480 34 slotAt (·.val / 17) fun _ b => univ.map ⟨turnAt b, turnAt_injective b⟩

theorem nineAlone_ok : nineAlone.Ok where
  scale := .inl rfl
  sizes := ⟨by norm_num, by norm_num, fun c => c.2⟩
  widths := ⟨le_rfl, le_rfl⟩
  stages := alone_ok.stages
  openers c _ := ⟨Subset.rfl, c.2.ge⟩
  places c j hj := by rw [filter_true_of_mem fun _ _ => hj, card_univ, Fintype.card_fin]; norm_num
  range _ _ _ _ _ _ _ := wobble_range _ _
theorem allInRuns_ok : allInRuns.Ok where
  scale := .inr (.inr rfl)
  sizes := ⟨by norm_num, by norm_num, fun c => c.2⟩
  widths := ⟨le_rfl, le_rfl⟩
  stages := inRuns_ok.stages
  openers c b := ⟨fun j _ => by rw [show allInRuns.signers c = univ from eq_univ_of_card _ (c.2.trans (Fintype.card_fin 17).symm)]; exact mem_univ j,
    by simp⟩
  places c j _ := (opens_many j).trans (card_le_card fun i hi => by
    obtain ⟨t, ht⟩ := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, mem_map.2 ⟨t, mem_univ _, Fin.ext ht⟩⟩)
  range _ _ _ _ _ _ _ := wobble_range _ _

/-- **Both rows are in bounds with the engine's rule.** The engine serves each row, the cut is that of the claim on the rate, and no window is empty. -/
theorem seventeen_rows : ∀ x ∈ [(seventeen 308 seatTwelve, nineAlone), (seventeen 340 seatTen, allInRuns)], let p := x.1.onto x.2
    p.Ok ∧ p.Priced ∧ x.1.Serves x.2 ∧ ∀ i, ∃ v, p.Inside i v := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have v : (4000000 : Fq).val = 4000000 := by decide +kernel
  refine ⟨⟨Lift.onto_ok (seventeen_ok _ _).2.2.2 nineAlone_ok, ⟨rfl, rfl, Rate.least_priced rfl, fun i => (seventeen_short _ _ _).trans (by norm_num)⟩,
      ⟨le_rfl, le_rfl, fun i j h => ?_⟩, fun i => ⟨4000000, ?_⟩⟩,
    Lift.onto_ok (seventeen_ok _ _).2.2.2 allInRuns_ok, ⟨rfl, rfl, Rate.least_priced rfl, fun i => (seventeen_short _ _ _).trans (by norm_num)⟩,
      ⟨le_rfl, le_rfl, fun i j h => ?_⟩, fun i => ⟨4000000, ?_⟩⟩
  · have : i.val / 768 * 154 + i.val % 768 % 154 = j.val / 768 * 154 + j.val % 768 % 154 := congrArg Fin.val h
    have := i.2; have := j.2
    exact if_congr (by omega) rfl rfl
  · have := seventeen_short 308 seatTwelve (seatTwelve i).2
    show (seventeen 308 seatTwelve).above (seatTwelve i).2 + _ ≤ _ ∧ _ + (seventeen 308 seatTwelve).below (seatTwelve i).2 + _ < 8380417
    rw [v]; omega
  · have : (slotAt i).val * 10 + i.val % 768 / 17 % 10 = (slotAt j).val * 10 + j.val % 768 / 17 % 10 := congrArg Fin.val h
    exact Fin.ext (show (slotAt i).val = (slotAt j).val by omega)
  · have := seventeen_short 340 seatTen (seatTen i).2
    show (seventeen 340 seatTen).above (seatTen i).2 + _ ≤ _ ∧ _ + (seventeen 340 seatTen).below (seatTen i).2 + _ < 8380417
    rw [v]; omega

end MoulinCores.Witness
