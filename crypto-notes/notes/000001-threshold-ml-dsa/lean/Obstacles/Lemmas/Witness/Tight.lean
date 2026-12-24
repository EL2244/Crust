import Obstacles.Lemmas.Main
/-! The premises of the lemmas can be met, and the bound on packing is tight. -/
namespace Obstacles.Lemmas.Witness
open Finset
open scoped NNReal

/-- Seven parties, one corrupt, two secrets on a polynomial of degree 2: the secrets are hidden, and a product opens
through one false value, with equality in `2k + 4f ≤ N + 1`. -/
theorem packing_tight :
    let pts : Finset ℚ := {1, 2, 3, 4, 5, 6, 7}
    let slots : Finset ℚ := {0, -1}
    (∀ C ⊆ pts, C.card = 1 → Private C slots 2) ∧ Corrected pts (2 * 2) 1 0 ∧
      2 * slots.card + 4 * 1 = pts.card + 1 := by
  intro pts slots
  have hd : Disjoint pts slots := by simp only [pts, slots]; decide +kernel
  have hp : pts.card = 7 := by simp only [pts]; decide +kernel
  have hs : slots.card = 2 := by simp only [slots]; decide +kernel
  have h0 : (0 : ℚ) ∈ slots := by simp [slots]
  refine ⟨fun C hC hc => ?_, ?_, by omega⟩
  · exact (thresholds ℚ C slots 2 0 0 (hd.mono_left hC) h0).2.2.2 (by omega)
  · exact (thresholds ℚ pts slots (2 * 2) 1 0 hd h0).2.1.2 (by omega)

/-- With six parties the same product is not corrected. -/
theorem six_fail : ¬ Corrected ({1, 2, 3, 4, 5, 6} : Finset ℚ) (2 * 2) 1 0 := fun h => by
  have hp : ({1, 2, 3, 4, 5, 6} : Finset ℚ).card = 6 := by decide +kernel
  have := (thresholds ℚ {1, 2, 3, 4, 5, 6} {0} (2 * 2) 1 0 (by decide +kernel) (by simp)).2.1.1 h
  omega

/-- A table at the constants of Moulin's key, in a few digits: 256 positions, 49 signs, 127 lags and scores of deviation
`0.00623`, for given correlations. Eight scores reach three deviations, and the base is `base` deviations. -/
noncomputable def moulin (base Φ Γ₀ : ℝ) (Γ : Fin 127 → ℝ) : Table (Fin 256) (Fin 127) where
  φ j := if j.val < 8 then 3 * 0.00623 else -0.00623
  α j := if j.val < 8 then 3.242 * 0.00623 else base * 0.00623
  Γ := Γ
  Γ₀ := Γ₀
  α₀ := base * 0.00623
  Φ := Φ
  cap := 0.00000403
  τ := 49

/-- The offsets cover base and scores within the slack of `0.242` deviations, the total covers the offsets, a pass has
the public rate times `exp θ`, and this rate is at least `g`. -/
def Met (t : Table (Fin 256) (Fin 127)) (g : ℝ) (c : Fin 256 → SignType) (a : Fin 127 → ℤ) : Prop :=
  (∀ j, max t.α₀ |t.φ j| ≤ t.α j ∧ t.α j ≤ max t.α₀ (|t.φ j| + 0.242 * 0.00623)) ∧ t.offsets ≤ t.Φ ∧
    t.pass c a = ENNReal.ofReal (publicRate t.Φ t.cap a * Real.exp (t.θ c a)) ∧ g ≤ publicRate t.Φ t.cap a

theorem moulin_met (base Φ g Γ₀ : ℝ) (Γ : Fin 127 → ℝ) (hb : 1 ≤ base) (hb' : base ≤ 3)
    (hΦ : (26 + 41 * base) * 0.00623 ≤ Φ) (hΦ' : Φ ≤ 2) (hg : g ≤ (1 - (Φ + 0.0077) / 128) ^ 128) (h₀ : 0 ≤ Γ₀)
    (hΓ : ∀ d, |Γ d| ≤ 0.00000403) (c : Fin 256 → SignType) (a : Fin 127 → ℤ) (hc : #{j | c j ≠ 0} = 49)
    (ha : ∀ d, |a d| ≤ 15) : Met (moulin base Φ Γ₀ Γ) g c a := by
  have h8 : #{j : Fin 256 | j.val < 8} = 8 := by decide +kernel
  have h248 : #{j : Fin 256 | ¬ j.val < 8} = 248 := by decide +kernel
  have hα : ∀ j, max (moulin base Φ Γ₀ Γ).α₀ |(moulin base Φ Γ₀ Γ).φ j| ≤ (moulin base Φ Γ₀ Γ).α j := fun j => by
    simp only [moulin, max_le_iff, abs_le]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hA : (moulin base Φ Γ₀ Γ).offsets ≤ Φ := by
    simp only [moulin, Table.offsets, sum_ite, sum_const, h8, h248, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  refine ⟨fun j => ⟨hα j, ?_⟩, hA, (product_form _ _ (moulin base Φ Γ₀ Γ) c a hα hΓ hc ha).2 ?_, ?_⟩
  · simp only [moulin]
    split_ifs
    · exact le_max_of_le_right (by linarith [le_abs_self (3 * 0.00623 : ℝ)])
    · exact le_max_left _ _
  · refine hA.trans ?_
    simp only [moulin]
    push_cast
    linarith
  · have hs : ∑ d, |(a d : ℝ)| ≤ 127 * 15 := by
      have := sum_le_card_nsmul univ (fun d => |(a d : ℝ)|) 15 fun d _ => by exact_mod_cast ha d
      simpa using this
    have h1 : 1 - (Φ + 0.0077) / 128 ≤ Real.exp (-((Φ + 0.0077) / 128)) := by
      linarith [Real.add_one_le_exp (-((Φ + 0.0077) / 128))]
    refine hg.trans ((pow_le_pow_left₀ (by linarith) h1 128).trans ?_)
    rw [← Real.exp_nat_mul, publicRate]
    refine Real.exp_le_exp.2 ?_
    simp only [moulin]
    push_cast
    linarith

/-- At both cuts of Table 1, where the base is over zero, the table serves all correlations under the cap and each
challenge of 49 signs with lags of at most 15, at a public rate of at least `0.24` and `0.30`. -/
theorem table_met (Γ₀ : ℝ) (Γ : Fin 127 → ℝ) (h₀ : 0 ≤ Γ₀) (hΓ : ∀ d, |Γ d| ≤ 0.00000403) (c : Fin 256 → SignType)
    (a : Fin 127 → ℤ) (hc : #{j | c j ≠ 0} = 49) (ha : ∀ d, |a d| ≤ 15) :
    Met (moulin 2.85 1.403 Γ₀ Γ) 0.24 c a ∧ Met (moulin 2.5 1.164 Γ₀ Γ) 0.30 c a :=
  ⟨moulin_met _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₀ hΓ c a hc ha,
    moulin_met _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₀ hΓ c a hc ha⟩

end Obstacles.Lemmas.Witness
