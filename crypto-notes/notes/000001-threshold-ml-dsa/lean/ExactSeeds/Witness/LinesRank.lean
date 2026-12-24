import ExactSeeds.Proof.LinesRankCodes
/-! # Controls for the rank of the circulant codes -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Matrix Lines

/-- A code does not hide against `C` if one of its rows reads dealers of `C` only. -/
theorem not_hides_of_row {P κ ι : Type} [Fintype κ] [Fintype ι] (c : Code P κ ι) (m f : ℕ) [Fact m.Prime] (C : Finset P)
    (hC : #C ≤ f) (i : κ) (h : ∀ d, c.dealer d ∉ C → c.E i d = 0) : ¬ c.Hides m f := fun hh => by
  have e := hh C hC
  rw [Matrix.rank_eq_finrank_span_row] at e
  refine (linearIndependent_iff_card_eq_finrank_span.2 e.symm).ne_zero i (funext fun d => ?_)
  simp [Matrix.row, Code.mod, h d.1 d.2]
/-- The code for nine parties with the term `X^8` of its product left out. -/
def short9 : Code (ZMod 9) (ZMod 9) (Option (Fin 1) × ZMod 9) :=
  { code9 with E := fun i d => if d.1 = some 0 ∧ i - d.2 = 8 then 0 else code9.E i d }
/-- The code for seventeen parties with the term `X^15` of its product left out. -/
def short17 : Code (ZMod 17) (ZMod 17) (Option (Fin 2) × ZMod 17) :=
  { code17 with E := fun i d => if (d.1 = some 0 ∧ i - d.2 = 15) ∨ (d.1 = some 1 ∧ i - d.2 = 14) then 0 else code17.E i d }
/-- With one term less, the code for nine parties loses rank off the set `{0, 2, 4, 8}`, modulo both primes. -/
theorem short9_loses : ¬ short9.Hides q 4 ∧ ¬ short9.Hides 1021 4 :=
  haveI := Proof.Rank.primeQ
  have h : ∀ d, short9.dealer d ∉ ({0, 2, 4, 8} : Finset (ZMod 9)) → short9.E 0 d = 0 := by decide +kernel
  ⟨not_hides_of_row _ _ _ _ (by decide) 0 h, not_hides_of_row _ _ _ _ (by decide) 0 h⟩
/-- With one term less, the code for seventeen parties loses rank off a set of seven parties, modulo both primes. -/
theorem short17_loses : ¬ short17.Hides q 8 ∧ ¬ short17.Hides 1021 8 :=
  haveI := Proof.Rank.primeQ
  have h : ∀ d, short17.dealer d ∉ ({0, 9, 10, 13, 14, 15, 16} : Finset (ZMod 17)) → short17.E 0 d = 0 := by decide +kernel
  ⟨not_hides_of_row _ _ _ _ (by decide) 0 h, not_hides_of_row _ _ _ _ (by decide) 0 h⟩
/-- The bounds on the number of corrupt parties are tight: each code has a row that reads one dealer more than that. -/
theorem ranks_tight : ¬ code9.Hides q 5 ∧ ¬ code17.Hides q 9 :=
  haveI := Proof.Rank.primeQ
  have h : ∀ d, code9.dealer d ∉ ({0, 1, 2, 4, 8} : Finset (ZMod 9)) → code9.E 0 d = 0 := by decide +kernel
  have h' : ∀ d, code17.dealer d ∉ ({0, 2, 3, 9, 10, 13, 14, 15, 16} : Finset (ZMod 17)) → code17.E 0 d = 0 := by
    decide +kernel
  ⟨not_hides_of_row _ _ _ _ (by decide) 0 h, not_hides_of_row _ _ _ _ (by decide) 0 h'⟩
end ExactSeeds.Witness
