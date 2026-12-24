import LowerBounds.Reject.Many.Main
import LowerBounds.Reject.Check.Witness.Fips
/-! # An instance of many challenges

One party with FIPS 204's nonce meets `K` challenges, and the test picks one of them uniformly in secret and then runs
FIPS 204's test on `z` for it. The premises of `ManyExact` and `BoxManyExact` hold, and the pass rate is FIPS 204's
own, `(1048183/1048576)^1280`, which reaches the bound of `BoxManyExact`. The claims with an error apply at `ε = 0`. -/
noncomputable section
namespace LowerBounds.Reject.Many
open Classical Common Function Finset
open scoped ENNReal

variable {K : ℕ}

/-- One party with the stock key and FIPS 204's nonce, under the challenges `c k`. -/
def fipsMulti (c : Fin K → Fin 256 → ℤ) : Multi K (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) where
  key := boxInt 5 (-4) 8
  nonce _ := boxInt 5 (-((524288 : ℕ) : ℤ) + 1) (2 * 524288 - 1)
  resp k s y := y + scale (c k) s

/-- Pick a challenge uniformly in secret, then run FIPS 204's test on `z` under it. -/
def fipsPick (c : Fin K → Fin 256 → ℤ) (x : Fin 1 → Vec 5 ℤ × Vec 5 ℤ) (k : Fin K) : ℝ≥0∞ := fipsTest (c k) x / K

theorem fipsMulti_at (c : Fin K → Fin 256 → ℤ) (k : Fin K) : (fun _ : Fin 1 => (fipsMulti c).at k) = fipsParty (c k) :=
  rfl

theorem shown_div {U R Z : Type} (A : Party U R Z) (f : U × R → ℝ≥0∞) (a : ℝ≥0∞) :
    A.shown (fun y => f y / a) = fun u z => A.shown f u z / a := by
  funext u z
  unfold Party.shown
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun r => ?_
  split_ifs <;> simp [mul_assoc]

theorem fipsTest_le (c : Fin 256 → ℤ) (x : Fin 1 → Vec 5 ℤ × Vec 5 ℤ) : fipsTest c x ≤ 1 := by
  unfold fipsTest; split_ifs <;> simp

/-- **The premises of `ManyExact` hold, and the pass rate is FIPS 204's.** -/
theorem fips_many [NeZero K] (c : Fin K → Fin 256 → ℤ) (hc : ∀ k, IsChallenge (c k)) :
    (∀ x, ∑ k, fipsPick c x k ≤ 1) ∧ KeyFreeM (fun _ : Fin 1 => fipsMulti c) (fipsPick c) ∧
      LandsM (fun _ : Fin 1 => fipsMulti c) (fipsPick c) Verifies ∧
      passUnder (fun _ : Fin 1 => (fipsMulti c).state) (fun x => ∑ k, fipsPick c x k) =
        ((1048183 : ℝ≥0∞) / 1048576) ^ 1280 := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  refine ⟨fun x => ?_, fun j x hx => ?_, fun x k _ hx => ?_, ?_⟩
  · calc ∑ k, fipsPick c x k ≤ ∑ _k : Fin K, (1 : ℝ≥0∞) / K :=
          sum_le_sum fun k _ => ENNReal.div_le_div_right (fipsTest_le _ _) _
      _ = 1 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_div_cancel hK0 hKt]
  · have hkf : ∀ k, KeyFree (fipsParty (c k)) (fipsTest (c k)) := fun k => (fipsIsBest (c k) (hc k)).1
    choose G hG using fun k => hkf k j x hx
    refine ⟨fun k z => G k z / K, fun u hu k => ?_⟩
    show (fipsParty (c k) j).shown (fun y => fipsTest (c k) (update x j y) / K) u = _
    rw [shown_div]
    beta_reduce
    rw [hG k u hu]
  · unfold fipsPick at hx
    have : fipsTest (c k) x ≠ 0 := fun h => hx (by rw [h, ENNReal.zero_div])
    unfold fipsTest at this
    split_ifs at this with h
    · exact h
    · exact absurd rfl this
  · unfold passUnder
    rw [meanM_finsum]
    have hk : ∀ k, mean (each 1 fun _ => (fipsMulti c).state) (fun x => fipsPick c x k) =
        ((1048183 : ℝ≥0∞) / 1048576) ^ 1280 / K := by
      intro k
      unfold fipsPick
      simp only [div_eq_mul_inv]
      unfold mean
      simp only [← mul_assoc, ENNReal.tsum_mul_right]
      congr 1
      exact (fipsIsBest (c k) (hc k)).2.1
    simp only [hk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.mul_div_cancel hK0 hKt]

/-- The K-game of these parties with one value of the data. -/
def fipsGame [NeZero K] (c : Fin K → Fin 256 → ℤ) (hc : ∀ k, IsChallenge (c k)) :
    MGame Unit (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) 1 K where
  chal := PMF.pure ()
  party _ _ := fipsMulti c
  acc _ := fipsPick c
  acc_le _ x := (fips_many c hc).1 x

/-- **The premise of `ManyFreeInputs` and of `OneOfMany` holds with no error.** -/
theorem fips_one [NeZero K] (c : Fin K → Fin 256 → ℤ) (hc : ∀ k, IsChallenge (c k)) :
    (fipsGame c hc).ErrsAtMost (fun _ _ _ => Check.l1Measure (boxInt 5 (-4) 8)) fun _ => 0 := by
  intro k j σ hσ _
  have hkf : KeyFree (fun _ : Fin 1 => (fipsMulti c).at k) fun x => fipsPick c x k := fun j x hx => by
    obtain ⟨G, hG⟩ := (fips_many c hc).2.1 j x hx
    exact ⟨G k, fun u hu => hG u hu k⟩
  exact (mean_mono _ fun d _ => (Check.exact_err _ _ hkf j (σ d) (hσ d)).le).trans (mean_const _ 0).le

end LowerBounds.Reject.Many
