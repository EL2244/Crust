import LowerBounds.Reject.Widths.Proof.Mean
import LowerBounds.Reject.Main
/-! # The integer factor lies under the real one

Each integer point of the inner box is the upper corner of a unit cube of reals. The cubes are disjoint, lie in the
inner box, and move the sum by less than `T`. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function Finset LowerBounds.Reject LowerBounds.Reject.Check
open scoped ENNReal

variable {T : ℕ}

/-- The unit cube below an integer point. -/
def cube (p : Fin T → ℤ) : Set (Fin T → ℝ) := Set.pi Set.univ fun j => Ioc ((p j : ℝ) - 1) (p j)

theorem volume_cube (p : Fin T → ℤ) : volume (cube p) = 1 := by
  rw [cube, Real.volume_pi_Ioc]; simp

theorem cube_disjoint {p q : Fin T → ℤ} (h : p ≠ q) : Disjoint (cube p) (cube q) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine Set.disjoint_left.2 fun v hp hq => hj ?_
  have a := hp j (Set.mem_univ j); have b := hq j (Set.mem_univ j)
  simp only [Set.mem_Ioc] at a b
  have h1 : p j - 1 < q j := by exact_mod_cast (show ((p j - 1 : ℤ) : ℝ) < q j by push_cast; linarith)
  have h2 : q j - 1 < p j := by exact_mod_cast (show ((q j - 1 : ℤ) : ℝ) < p j by push_cast; linarith)
  omega

theorem boxBelowReal_holds : BoxBelowReal := by
  intro T a b ha
  set x : Fin T → ℕ := fun j => a j - b with hx
  have hx1 : ∀ j, 1 ≤ x j := fun j => by simp only [x]; have := ha j; omega
  have hxa : ∀ j, (x j : ℝ) = (a j : ℝ) - b := fun j => by
    simp only [x]; rw [Nat.cast_sub (by have := ha j; omega)]
  have hxz : ∀ j, ((x j : ℕ) : ℤ) = (a j : ℤ) - b := fun j => by
    simp only [x]; push_cast [Nat.cast_sub (show b ≤ a j by have := ha j; omega)]; ring
  set F := (Fintype.piFinset fun j => Icc (-(x j : ℤ) + 1) (x j)).filter fun w : Fin T → ℤ => |∑ j, w j| < 524092
    with hF
  set K : ℝ≥0∞ := ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ with hK
  have hbf : boxFactorAt a (fun _ => b) = ∑ w ∈ F, K := by
    unfold boxFactorAt
    rw [tsum_eq_sum (s := F)]
    · refine sum_congr rfl fun w hw => if_pos ?_
      simp only [hF, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hw
      refine ⟨fun j => ?_, hw.2⟩
      have := hw.1 j; have := hxz j
      dsimp only at *
      constructor <;> omega
    · intro w hw
      refine if_neg fun hc => hw ?_
      simp only [hF, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j => ?_, hc.2⟩
      have := hc.1 j; have := hxz j
      dsimp only at *
      constructor <;> omega
  have hKr : K.toReal = ∏ j, (2 * ((x j : ℝ) + b))⁻¹ := by
    rw [hK, ENNReal.toReal_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hxa]; push_cast; ring
  have hcount : ((F.card : ℝ≥0∞)) ≤ volume {w : Fin T → ℝ | (∀ j, |w j| ≤ (a j : ℝ) - b) ∧
      |∑ j, w j| < 524091 + T} := by
    have hU : (⋃ p ∈ F, cube p) ⊆ {w : Fin T → ℝ | (∀ j, |w j| ≤ (a j : ℝ) - b) ∧ |∑ j, w j| < 524091 + T} := by
      intro v hv
      simp only [Set.mem_iUnion] at hv
      obtain ⟨p, hp, hv⟩ := hv
      simp only [hF, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hp
      have hvj : ∀ j, ((p j : ℝ) - 1 < v j ∧ v j ≤ p j) := fun j => hv j (Set.mem_univ j)
      have hpj : ∀ j, (-(x j : ℝ) + 1 ≤ p j ∧ (p j : ℝ) ≤ x j) := fun j => by
        have := (hp.1 j); constructor <;> [exact_mod_cast this.1; exact_mod_cast this.2]
      refine ⟨fun j => ?_, ?_⟩
      · rw [abs_le, ← hxa]; constructor <;> linarith [hvj j, hpj j]
      · have hs : |(∑ j, (p j : ℝ))| ≤ 524091 := by
          have h1 : |∑ j, p j| ≤ 524091 := by have := hp.2; omega
          have h2 : (∑ j, (p j : ℝ)) = ((∑ j, p j : ℤ) : ℝ) := by push_cast; rfl
          rw [h2, ← Int.cast_abs]; exact_mod_cast h1
        rw [abs_le] at hs
        have up : ∑ j, v j ≤ ∑ j, (p j : ℝ) := sum_le_sum fun j _ => (hvj j).2
        rcases Nat.eq_zero_or_pos T with hT | hT
        · subst hT; simp
        · have lo : ∑ j, ((p j : ℝ) - 1) < ∑ j, v j :=
            sum_lt_sum_of_nonempty ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun j _ => (hvj j).1
          simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at lo
          rw [abs_lt]
          have : (0 : ℝ) < T := by exact_mod_cast hT
          constructor <;> linarith
    calc (F.card : ℝ≥0∞) = ∑ p ∈ F, volume (cube p) := by simp [volume_cube]
      _ = volume (⋃ p ∈ F, cube p) := (measure_biUnion_finset (fun p _ q _ h => cube_disjoint h)
          fun p _ => MeasurableSet.univ_pi fun j => measurableSet_Ioc).symm
      _ ≤ _ := measure_mono hU
  rw [realFactor, hbf, ENNReal.toReal_sum (fun _ _ => ?_), sum_const, nsmul_eq_mul, hKr]
  · simp only [hxa, sub_add_cancel]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => inv_nonneg.2 (by positivity))
    have hfin : volume {w : Fin T → ℝ | (∀ j, |w j| ≤ (a j : ℝ) - b) ∧ |∑ j, w j| < 524091 + T} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (mass_ne_top (fun j => (a j : ℝ) - b) Set.univ) (measure_mono fun w hw => ?_)
      simp only [cut, Set.mem_ofPred_eq, Set.mem_univ, and_true]; exact hw.1
    have := ENNReal.toReal_mono hfin hcount
    simpa using this
  · exact ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.2 (by have := ha j; exact_mod_cast (by omega : 2 * a j ≠ 0))

end LowerBounds.Reject.Widths
