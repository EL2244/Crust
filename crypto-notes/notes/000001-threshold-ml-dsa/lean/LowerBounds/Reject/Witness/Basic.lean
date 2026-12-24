import LowerBounds.Reject.Main
/-! # Instances and controls

Two parties with key parts of stock size and boxes that add up within the verifier's bound: local tests pass with chance
over 1/9, no exactly key-free test passes with chance over 3/20, and the test that always passes is therefore not
key-free. The same test meets the premises of `FreeInputs`, whose bound it reaches. `MeanShift` is met with equality.
Refusals: an instance, and two controls. Gaussian pieces have their instances beside their own claims. -/
noncomputable section
namespace LowerBounds.Reject.Witness
open Classical Common Function Finset
open scoped ENNReal

/-- A challenge. -/
def c₀ : Fin 256 → ℤ := fun k => if k.val < 49 then 1 else 0

theorem c₀_ok : IsChallenge c₀ := by
  refine ⟨fun k => by unfold c₀; split_ifs <;> simp, ?_⟩
  have : (univ.filter fun k : Fin 256 => c₀ k ≠ 0) = Finset.Iio (49 : Fin 256) := by
    ext k; simp [c₀, Fin.lt_def]
  rw [this, Fin.card_Iio]; rfl

/-- Ternary key parts are in the class, with size 1. -/
theorem ternary_hasSize : HasSize (boxInt 5 (-1) 2) 1 := by
  have h : ∀ s : Vec 5 ℤ, s ∈ (boxInt 5 (-1) 2).support ↔ ∀ i, -1 ≤ s i ∧ s i ≤ -1 + ((2 : ℕ) : ℤ) := by
    intro s
    rw [PMF.mem_support_iff, boxInt_apply]
    split_ifs with h
    · exact iff_of_true (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) h
    · exact iff_of_false (by simp) h
  refine hasSize_of_full (fun s hs i => ?_) fun s hs => (h s).2 fun i => ?_
  · have := (h s).1 hs i; rw [abs_le]; constructor <;> omega
  · rcases hs i with e | e | e <;> rw [e] <;> norm_num

/-- Two parties with key parts of stock size and half-widths 262,241. -/
def two : Fin 2 → Party (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) := fun _ => boxParty c₀ (boxInt 5 (-4) 8) 262241

theorem two_local : passRate two (localTest two Set.univ) =
    ∏ _j : Fin 2, (((262241 - 49 * 4 : ℕ) : ℝ≥0∞) / (262241 : ℕ)) ^ 1280 := by
  rw [local_attains, ceilingProduct]
  exact prod_congr rfl fun j _ => boxEnvelope c₀ _ 4 262241 c₀_ok stock_hasSize (by norm_num) (by norm_num)

/-- Local tests are key-free and pass with chance over 1/9. -/
theorem two_passes : KeyFree two (localTest two Set.univ) ∧ 1 / 9 ≤ (passRate two (localTest two Set.univ)).toReal := by
  refine ⟨localTest_keyFree _ _, ?_⟩
  rw [two_local, prod_const, card_univ, Fintype.card_fin, ← pow_mul, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, show 1280 * 2 = 256 * 10 from rfl, pow_mul]
  have h := one_add_mul_le_pow (a := (-(196 / 262241) : ℝ)) (by norm_num) 256
  have e : (((262241 - 49 * 4 : ℕ) : ℝ) / (262241 : ℕ)) = 1 + -(196 / 262241) := by norm_num
  rw [e]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 10)

/-- No exactly key-free test passes with chance over 3/20. -/
theorem two_bound (acc : (Fin 2 → Vec 5 ℤ × Vec 5 ℤ) → ℝ≥0∞) (h1 : ∀ x, acc x ≤ 1) (h2 : KeyFree two acc) :
    (passRate two acc).toReal ≤ 3 / 20 := by
  have h := boxSquare 2 c₀ (fun _ => boxInt 5 (-4) 8) (fun _ => 4) (fun _ => 262241) acc c₀_ok
    (fun _ => stock_hasSize) (fun _ => by norm_num) (by simp) h1 h2
  refine h.trans ?_
  have s : √(49 * ((4 : ℕ) : ℝ)) = 14 := by
    rw [show (49 * ((4 : ℕ) : ℝ)) = 14 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) 8)
  norm_num [sum_range_succ, Nat.factorial]

/-- Control: the test that always passes breaks the bound, so it has no exact key-free simulation. -/
theorem always_not_keyFree : ¬ KeyFree two fun _ => 1 := by
  intro h
  have := two_bound _ (fun _ => le_rfl) h
  rw [passRate, passUnder, mean_const] at this
  norm_num at this

/-- The local tests as a game with one value of the public data. -/
def game : Game Unit (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) 2 :=
  ⟨PMF.pure (), fun _ => two, fun _ => localTest two Set.univ, fun _ => localTest_le _ _⟩

/-- The premises of `FreeInputs` hold for this game at error 0, and the bound is reached. -/
theorem free_instance : ∃ (E : ErrorMeasure (Vec 5 ℤ) (Vec 5 ℤ)) (ρ lam : ℝ≥0∞),
    (∀ d j, OneParty (game.party d j) E ρ lam) ∧ lam * 0 < 1 ∧ game.KeyFreeWithin (fun _ _ => E) 0 ∧
      game.pass = ∏ _j : Fin 2, ρ / (1 - lam * 0) := by
  let κ := boxInt 5 (-4) 8
  let E : ErrorMeasure (Vec 5 ℤ) (Vec 5 ℤ) := ⟨l1Error κ, fun _ w F => l1Error_mix κ w F⟩
  let π : ℝ≥0∞ := ((((8 + 1 : ℕ) : ℝ≥0∞)) ^ (5 * 256))⁻¹
  have hπ : π ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have hmass : ∀ s ∈ κ.support, π ≤ κ s := by
    intro s hs
    rw [PMF.mem_support_iff] at hs
    simp only [κ, boxInt_apply] at hs ⊢
    split_ifs at hs ⊢
    · exact le_rfl
    · exact absurd rfl hs
  have hone : ∀ (P : Vec 5 ℤ → Prop) [DecidablePred P] s, s ∈ κ.support → P s →
      π ≤ mean κ fun s => if P s then 1 else 0 := by
    intro P _ s hs hP
    refine (hmass s hs).trans (le_trans (le_of_eq ?_) (ENNReal.le_tsum s))
    simp only [if_pos hP, mul_one]
  refine ⟨E, _, _, fun _ _ => boxQuantile c₀ κ 262241 196 π E rfl hπ (by norm_num) (by norm_num) fun i =>
    ⟨hone _ _ (extreme_mem c₀ c₀_ok stock_full i _ (Or.inl rfl)) (by rw [extreme_shift c₀ c₀_ok]; norm_num),
     hone _ _ (extreme_mem c₀ c₀_ok stock_full i _ (Or.inr rfl)) (by rw [extreme_shift c₀ c₀_ok]; norm_num)⟩,
    by simp, ?_, ?_⟩
  · intro j σ hσ _
    rw [zero_mul]
    refine (mean_mono _ (g := fun _ => 0) fun d _ => ?_).trans (mean_const _ 0).le
    refine (mean_mono _ (g := fun _ => 0) fun x hx => ?_).trans (mean_const _ 0).le
    have hp : Possible two x := fun i => hσ d i (by
      rw [PMF.mem_support_iff, each_apply] at hx
      exact fun h0 => hx (prod_eq_zero (mem_univ i) h0))
    obtain ⟨G, hG⟩ := localTest_keyFree two Set.univ j x hp
    refine (iInf_le _ G).trans ((mean_mono _ (g := fun _ => 0) fun u hu => ?_).trans (mean_const _ 0).le)
    have := hG u hu
    simp only [game, this, tsub_self, add_zero, tsum_zero, le_refl]
  · simp only [mul_zero, tsub_zero, div_one]
    unfold Game.pass Game.passWith
    exact (mean_pure _ _).trans two_local

/-- `MeanShift` is met with equality: one fair sign, and a test that passes on `+1`. -/
theorem mean_tight :
    let y : Bool → ℝ := fun o => if o then 1 else -1
    let acc : Bool → ℝ := fun o => if o then 1 else 0
    (∑ o, 1 / 2 * y o = 0 ∧ ∑ o, 1 / 2 * (y o * y o) = 1 ∧ ∑ o, 1 / 2 * acc o = 1 / 2) ∧
      ((∑ o, 1 / 2 * acc o * y o) / (1 / 2)) ^ 2 = 1 * (1 / (1 / 2) - 1) / 1 ^ 2 := by
  norm_num

/-- Two parties that each pass with chance 1/2 meet the premise on refusals. -/
theorem refusals_instance : (1 : ℝ) ≤ ∑ _i : Fin 2, (1 - 1 / 2) := by norm_num

/-- Control: at pass chances 3/4 no flags with honest rates block every attempt. -/
theorem control_rates : ¬ ∃ w, Blocking (fun _ : Fin 2 => (3 / 4 : ℝ)) w := by
  rintro ⟨w, h⟩
  have := blocking_necessary _ w h
  norm_num at this

/-- Three or more parties that each pass with chance at most 2/3 meet the premise on refusals. Rime's rows with stock
pieces and `T ≥ 3` pass at `1/M` of at most 0.665. -/
theorem three_signers {T : ℕ} (hT : 3 ≤ T) (a : Fin T → ℝ) (ha : ∀ i, a i ≤ 2 / 3) : 1 ≤ ∑ i, (1 - a i) := by
  have h := Finset.card_nsmul_le_sum Finset.univ (fun i => 1 - a i) (1 / 3) fun i _ => by linarith [ha i]
  have : (3 : ℝ) ≤ T := by exact_mod_cast hT
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- Control: if two parties each pass with chance above 1/2, no flags with honest rates block every attempt. Rime's rows with
stock pieces, `T = 2` and `N ≤ 5` pass at `1/M` of at least 0.53. -/
theorem two_signers (a : Fin 2 → ℝ) (ha : ∀ i, 1 / 2 < a i) : ¬ ∃ w, Blocking a w := by
  rintro ⟨w, h⟩
  have := blocking_necessary _ w h
  rw [Fin.sum_univ_two] at this
  linarith [ha 0, ha 1]

/-- Control: a cheater that draws its flag without seeing the honest one, at an honest rate, does not block. -/
theorem control_rushing (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ¬ Blocking (fun i : Fin 2 => if i = 0 then a else b) fun x => coin a (x 0) * coin b (x 1) := by
  intro h
  have := h.noAll
  simp only [coin, if_true] at this
  exact (mul_pos ha hb).ne' this

end LowerBounds.Reject.Witness
