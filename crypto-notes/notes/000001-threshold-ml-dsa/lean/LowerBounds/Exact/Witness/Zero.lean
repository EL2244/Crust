import LowerBounds.Exact.Proof.View
import LowerBounds.Exact.Proof.Seldom
import Common.Regularity.Main
/-! # Witnesses: the bound is met by a regular matrix, and fails to be small at a degenerate one

At the zero matrix every attempt shows `w₁ = 0`, while the simulation shows a uniform `w₁`, so the two lie almost a
whole unit apart. The regularity of the matrix is what makes the view simulatable. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

/-- Some matrix has `fine` at most `2^-395`. -/
theorem exists_regular : ∃ A : Mat, fine A ≤ 1 / 2 ^ 395 := by
  by_contra h
  simp only [not_exists, not_le] at h
  have := Common.Regularity.Main.meanFine.2
  have hlt : 1 / 2 ^ 395 < 𝔼 A : Mat, fine A := by
    rw [expect_eq_sum_div_card, lt_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
    calc 1 / 2 ^ 395 * (#(univ : Finset Mat) : ℝ) = ∑ A : Mat, (1 / 2 ^ 395 : ℝ) := by simp [mul_comm]
      _ < ∑ A, fine A := sum_lt_sum_of_nonempty univ_nonempty fun A _ => h A
  linarith

theorem hi_zero : hi 0 = 0 := by decide

theorem count_cell0 : #{w : Fq | hi w = 0} = 523777 := by
  have hl : least 0 = -261888 := by simp [least]
  have e : ({w : Fq | hi w = 0} : Finset Fq) = span (523776 * (0 : ZMod 16).val + least 0) (261889 - least 0).toNat :=
    Finset.ext fun s => by rw [mem_filter, ← cell_iff]; simp
  rw [e, card_span _ (by rw [hl]; decide), hl]
  rfl

theorem le_statDist {β : Type} (p p' : PMF β) (E : Set β) :
    |(p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal| ≤ statDist p p' :=
  le_ciSup (f := fun E : Set β => |(p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal|)
    ⟨1, fun _ ⟨E, hE⟩ => hE ▸ abs_sub_le_of_nonneg_of_le ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact om_le_one _ _))
      ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact om_le_one _ _))⟩ E

/-- At the zero matrix the view of an attempt lies almost a whole unit from its simulation. -/
theorem zero_far (H : Bytes → Out) (s : Pair) (mu : Bytes) :
    1 - ((523777 : ℝ) / 8380417) ^ 1536 ≤
      statDist (law (Prod.fst <$> attempt (fixedHash H) 0 s mu)) (law (simulate (fixedHash H) (image 0 s) mu)) := by
  refine le_trans ?_ (le_statDist _ _ {v : View | v.1 = 0})
  rw [law_attempt, law_simulate, measure_box (fun y => out H mu (keyedMarks H 0 s mu y)),
    measure_box_bind (fun y u => out H mu (flatMarks H (image 0 s) mu y u))]
  have hs : (span (-524287) 1048576).Nonempty := ⟨nonceAt 0, (mem_span_nonce _).2 ⟨0, rfl⟩⟩
  have hne : (Fintype.piFinset fun _ : Fin (5 * 256) => span (-524287) 1048576).Nonempty :=
    Fintype.piFinset_nonempty.2 fun _ => hs
  have h1 : ∀ y, out H mu (keyedMarks H 0 s mu y) ∈ {v : View | v.1 = 0} := fun y => by
    show (fun k => hi ((0 : Mat).app y k)) = 0
    funext k
    rw [Common.Regularity.zero_app]
    exact hi_zero
  have h2 : ∀ y u, out H mu (flatMarks H (image 0 s) mu y u) ∈ {v : View | v.1 = 0} ↔ ∀ k, hi (u k) = 0 :=
    fun y u => funext_iff
  simp only [h1, if_true, h2, expect_const hne]
  have e : (𝔼 u : Vec 6 Fq, if ∀ k, hi (u k) = 0 then (1 : ℝ) else 0) = ((523777 : ℝ) / 8380417) ^ 1536 := by
    rw [show (fun u : Vec 6 Fq => if ∀ k, hi (u k) = 0 then (1 : ℝ) else 0) =
      fun u => ∏ k, if hi (u k) = 0 then (1 : ℝ) else 0 from funext fun u => by simp [Finset.prod_boole],
      expect_prod_pi (n := 6 * 256) (fun x : Fq => if hi x = 0 then (1 : ℝ) else 0), expect_ite, count_cell0, card_univ,
      ZMod.card]
    norm_num
  rw [e]
  exact le_abs_self _

end LowerBounds.Exact
