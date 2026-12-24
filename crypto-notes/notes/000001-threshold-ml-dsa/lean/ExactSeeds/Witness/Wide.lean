import ExactSeeds.Proof.Wide
import Common.Tools.StatDist
/-! # Witnesses for the distance of the finer view

The number `wide` is a supremum of chances and distances, so it lies between 0 and 1. Some matrix meets the bound on the mean,
and the zero matrix is far from it. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Proof.Wide
open scoped BigOperators
attribute [local irreducible] finerLaw

theorem wide_term_le_one (p p' : PMF Finer) (E : Set Finer) : max (statDist p p') (p.toOuterMeasure E).toReal ≤ 1 :=
  max_le (statDist_le_one _ _) (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using event_le_one p E))

/-- The supremum is a true one: it bounds the distance for each choice of sets. -/
theorem statDist_le_wide {B : ℕ} (A : Mat) (D : Tops → Vec 6 (Finset ℤ)) (hD : ∀ a k, #(D a k) ≤ B) :
    statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw) ≤ wide B A :=
  (le_max_left _ _).trans (le_ciSup (f := fun D : {D : Tops → Vec 6 (Finset ℤ) // ∀ a k, #(D a k) ≤ B} =>
    max (statDist (finerLaw D (realDraw A)) (finerLaw D middleDraw))
      ((finerLaw D (realDraw A)).toOuterMeasure {v | 200 < #{k | v.2.2.2 k ≠ none}}).toReal)
    ⟨1, by rintro _ ⟨D, rfl⟩; exact wide_term_le_one _ _ _⟩ ⟨D, hD⟩)

/-- The distance of the finer view lies between 0 and 1, for every bound on the sets and every matrix. -/
theorem wide_range (B : ℕ) (A : Mat) : 0 ≤ wide B A ∧ wide B A ≤ 1 :=
  ⟨(statDist_nonneg _ _).trans (statDist_le_wide A (fun _ _ => ∅) fun _ _ => Nat.zero_le B),
    ciSup_le fun _ => wide_term_le_one _ _ _⟩

/-- A bound on a mean is met at some point. -/
theorem exists_le_of_mean {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ} (h : 𝔼 a, f a ≤ c) : ∃ a, f a ≤ c := by
  by_contra n
  simp only [not_exists, not_le] at n
  have := sum_lt_sum_of_nonempty univ_nonempty fun a (_ : a ∈ univ) => n a
  rw [expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h
  rw [sum_const, nsmul_eq_mul] at this
  linarith

/-- One matrix meets the bound `2^-220` for all bounds on the sets at once. -/
theorem exists_wide : ∃ A, ∀ B ≤ 13 * 1023, wide B A ≤ 1 / 2 ^ 220 :=
  (exists_le_of_mean meanBound).imp fun A le B hB => (Proof.Wide.near B hB A).trans le

/-- Each cell has at most `G + 1` values. -/
theorem card_cell_le (α : ZMod 16) : #{w : Fq | top w = α} ≤ 523777 := by
  refine (card_le_card_of_injOn kappa (t := Icc (-1) 523775) (fun w _ => mem_coe.2 (mem_Icc.2 (Mix.kappa_range w)))
    fun w hw w' hw' e => Mix.eq_of_top
      ((mem_filter.1 (mem_coe.1 hw)).2.trans (mem_filter.1 (mem_coe.1 hw')).2.symm) e).trans ?_
  rw [Int.card_Icc]
  omega

/-- A control: at the zero matrix the high bits are always those of 0, so the real run is far from the middle run. The bound
on the mean does not hold for every matrix. -/
theorem wide_zero (B : ℕ) : 1 / 2 < wide B 0 := by
  let D : Sets := fun _ _ => ∅
  obtain ⟨E, hE⟩ : ∃ E : Set Finer, ∀ v, v ∈ E ↔ ∀ k, v.2.1 k = top 0 := ⟨{v | ∀ k, v.2.1 k = top 0}, fun _ => Iff.rfl⟩
  have d := (abs_event_sub_le _ _ E).trans (statDist_le_wide 0 D fun _ _ => Nat.zero_le B)
  have real : realMean 0 D (fun v => if v ∈ E then 1 else 0) = 1 := by
    refine Eq.trans (expect_congr rfl fun z _ => expect_congr rfl fun m _ => ?_) (realMean_const 0 D 1)
    refine if_pos ((hE _).2 fun k => ?_)
    rw [Regularity.zero_app]
    rfl
  have share : (𝔼 x : Fq, if top x = top 0 then (1 : ℝ) else 0) ≤ 1 / 4 := by
    have : (#{w : Fq | top w = top 0} : ℝ) ≤ 523777 := by exact_mod_cast card_cell_le (top 0)
    rw [expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q],
      div_le_iff₀ (by norm_num)]
    linarith
  have share0 : 0 ≤ 𝔼 x : Fq, if top x = top 0 then (1 : ℝ) else 0 := expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have mid : midMean D (fun v => if v ∈ E then 1 else 0) ≤ 1 / 4 := by
    refine expect_le univ_nonempty fun z _ => ?_
    have e (w : Vec 6 Fq) : (𝔼 m : Gate, if finer D (value z, w) m ∈ E then (1 : ℝ) else 0) =
        ∏ k, if top (w k) = top 0 then 1 else 0 := by
      have t (m : Gate) : (finer D (value z, w) m).2.1 = fun k => top (w k) := rfl
      refine (expect_congr rfl fun m _ => ?_).trans (Fintype.expect_const _)
      by_cases h : ∀ k, top (w k) = top 0
      · rw [if_pos ((hE _).2 (by rw [t]; exact h)), prod_eq_one fun k _ => if_pos (h k)]
      · obtain ⟨k, hk⟩ := not_forall.1 h
        rw [if_neg fun c => h (by have := (hE _).1 c; rwa [t] at this), prod_eq_zero (mem_univ k) (if_neg hk)]
    refine (expect_congr rfl fun w _ => e w).trans_le ?_
    rw [Mix.expect_pi fun _ (x : Fq) => if top x = top 0 then (1 : ℝ) else 0, prod_const, card_univ, Fintype.card_fin]
    exact (pow_le_of_le_one share0 (share.trans (by norm_num)) (by norm_num)).trans share
  rw [(laws 0 D E).1, (laws 0 D E).2, real] at d
  linarith [le_abs_self (1 - midMean D fun v => if v ∈ E then 1 else 0)]
end ExactSeeds.Witness
