import NistP.Small.Served.JoinedAt
/-! # A method changes the runs 1 and 17 alone -/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {D E : Dump} (l : D.combs.length = 4)
include l

theorem comb_under (j : ℕ) : (D.under E).comb j = if j < 4 then D.comb j else (D.under E).comb j := by
  split
  · simp only [Dump.comb, Dump.under, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
  · rfl

omit l in
theorem program_other {j : ℕ} (hj : j ≠ 1) : (D.under E).programs.getD j [] = D.programs.getD j [] := by simp [Dump.under, List.getD_eq_getElem?_getD, List.getElem?_set_ne hj.symm]
omit l in
theorem divides_under : (D.under E).divides = D.divides := by simp only [Dump.divides, program_other (show 19 ≠ 1 by decide)]

theorem run_under {i : ℕ} (hi : i < 19) (a : i ≠ 1) (b : i ≠ 17) : (D.under E).run i = D.run i := by
  have c : (D.under E).cells = D.cells := by funext x; cases x <;> rfl
  have p (l n) : (D.under E).places n l = D.places n l := by induction l generalizing n <;> simp only [Dump.places, *]
  have k (j) (hj : j < 4) : (D.under E).comb j = D.comb j := by rw [comb_under l, if_pos hj]
  have m (j x y) (o : Option ℕ) (u v w s) (hj : D.place j ≠ 1) (ho : o.all (· < 4)) : (D.under E).make j x y o u v w s = D.make j x y o u v w s := by
    have t : (D.under E).tablesGiven = D.tablesGiven := rfl
    cases o <;> simp only [Dump.make, c, p, show (D.under E).place j = D.place j from rfl, program_other hj, t, Option.map_some, Option.map_none] <;> [rfl; (rw [k _ (by simpa using ho)]; rfl)]
  have pl (j) (hj : j < 19) (a : j ≠ 1) : D.place j ≠ 1 := by unfold Dump.place; split_ifs <;> first | omega | (interval_cases j <;> first | contradiction | decide)
  have s : (D.under E).sums = D.sums := by simp only [Dump.sums, divides_under]; rfl
  have n : (D.under E).points = D.points := by simp only [Dump.points, k 0 (by decide)]
  have h : (D.under E).has = D.has := rfl
  interval_cases i <;> first | contradiction | (simp only [Dump.run, Dump.plain, Dump.idle, c, n, h, show (D.under E).top = D.top from rfl, show (D.under E).windows = D.windows from rfl, s, show (D.under E).form = D.form from rfl]; split_ifs <;> (repeat rw [m _ _ _ _ _ _ _ _ (pl _ (by decide) (by decide)) (by simp)]) <;> rfl)

theorem program_under {α δ} (S : Sig α δ) {i : ℕ} (hi : i < 19) (a : i ≠ 1) (b : i ≠ 17) : program S (D.under E).consts i = program S D.consts i := by
  have e : (D.under E).consts = { D.consts with
      shape := fun j => if j < 4 then D.consts.shape j else ((D.under E).comb j).shape, offset := fun j => if j < 4 then D.consts.offset j else D.constant ((D.under E).comb j).offset,
      method := E.method, extra := (D.under E).consts.extra } := by
    simp only [Dump.consts, divides_under]; congr 1 <;> funext j <;> rw [comb_under l] <;> split <;> rfl
  rw [e]
  interval_cases i <;> first | contradiction | rfl

/-- STATUS: what serves another run of a dump serves it under a method too. -/
theorem Serves.under [Routines] {env p A call C R X i} (hi : i ∈ D.numbers) (a : i ≠ 1) (b : i ≠ 17) (h : Serves env p A call C D R X i) : Serves env p A call C (D.under E) R X i := by
  by_cases lt : i < 100
  · have hi : i < 19 := by simp only [Dump.numbers, List.mem_append, List.mem_range, List.mem_range'_1] at hi; omega
    simpa only [Serves, Computes, Dump.runOf, Dump.givenOf, Dump.wantOf, Dump.refusing, treeOf, if_pos lt, run_under l hi a b, program_under l _ hi a b, show Spoilt (D.under E) = Spoilt D from rfl] using h
  · simpa only [Serves, Computes, Dump.runOf, Dump.givenOf, Dump.wantOf, treeOf, if_neg lt, show refusable i = [] by unfold refusable inRows; split_ifs <;> first | omega | rfl, List.not_mem_nil, false_imp_iff, implies_true,
      show digestRun (D.under E) = digestRun D from rfl] using h

/-- STATUS: the calls of a machine that serves the dump, and the two runs of the method at the values of PACE listed for them, are joined to the C under the method. -/
theorem Text.joined_under [Routines] {env p A call C R X wide} {paces : ℕ → List ℕ} (ne : ∀ i, paces i ≠ []) (w : ∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide)
    (h : ∀ i ∈ D.numbers, i ≠ 1 → i ≠ 17 → ∀ v ∈ paces i, Serves env p A call C (D.paced v) R X i) (m : ∀ i ∈ [1, 17], ∀ v ∈ paces i, Serves env p A call C ((D.under E).paced v) R X i)
    (c : Text.fit (D.under E)) (e : ∀ r, (call r).nArg = r.all) : Text.JoinedAt env p A call C (D.under E) R X wide paces :=
  .of ne w (fun i hi v hv => if a : i = 1 then m i (by simp [a]) v hv else if b : i = 17 then m i (by simp [b]) v hv else (h i hi a b v hv).under (D := D.paced v) l hi a b) c e

end NistP.Small
