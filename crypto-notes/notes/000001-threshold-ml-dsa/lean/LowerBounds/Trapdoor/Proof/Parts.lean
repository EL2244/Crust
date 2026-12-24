import LowerBounds.Trapdoor.Proof.Decode
import LowerBounds.Trapdoor.Proof.Entropy
import Common.Tools.StatDistBind
/-! # Parts (i) to (iii), and the figures at ML-DSA-65 -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ} {S : Merge Γ u} {C : Efficient S} {E : (j : Fin u) → Extractor S j} {δ δ' φ : ℝ}

theorem toReal_le_add {a b c : ℝ≥0∞} (h : a ≤ b + c) (hb : b ≤ 1) (hc : c ≤ 1) : a.toReal ≤ b.toReal + c.toReal := by
  have tb := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have tc := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  rw [← ENNReal.toReal_add tb tc]; exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨tb, tc⟩) h

/-- One side of part (ii). -/
theorem real_le (P : Premises C E δ δ' φ) (j : Fin u) {χ : S.View → PMF Bool} (h : C.test χ) :
    S.chance S.real χ ≤ S.chance (E j).view χ + (δ + δ' + φ) := by
  have a := toReal_le_add (S.le_tested χ) (S.acceptE_le_one _) le_rfl
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (S.acceptE_le_one _)),
    ← S.accept_eq, ← S.accept_eq, ENNReal.toReal_one] at a
  have b := P.extracts j _ (P.closed.tested χ h)
  have c := toReal_le_add (((E j).tested_le χ).trans (add_le_add le_rfl (E j).silent_le)) (PMF.coe_le_one _ _)
    (sufE_le_one _)
  rw [← Extractor.extract_eq, ← suf_eq] at c
  have d := P.strong _ (P.closed.quiet _ (P.efficient j))
  have e := P.complete
  simp only [Merge.chance]; linarith
theorem chance_negate (D : PMF S.View) (χ : S.View → PMF Bool) : S.chance D (negate χ) = 1 - S.chance D χ := by
  rw [Merge.chance, Merge.chance, ← toReal_false]
  congr 1
  rw [bind_apply_ex, bind_apply_ex]
  congr 1; funext w
  rw [negate, apply_eq_ex, ex_map, ex_bool]; simp
theorem looks_real_claim : LooksRealClaim (Γ := Γ) (u := u) := by
  intro S C E δ δ' φ P j χ h
  have a := real_le P j h
  have b := real_le P j (P.closed.negate χ h)
  rw [chance_negate, chance_negate] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The extractor's state decodes. -/
theorem state_decodes (P : Premises C E δ δ' φ) (j : Fin u) : (E j).missWithState ≤ δ + δ' + φ := by
  have a := toReal_le_add (E j).honest_le (PMF.coe_le_one _ _) (sufE_le_one _)
  rw [← Extractor.extract_eq, ← suf_eq, toReal_false] at a
  have b := P.extracts j _ P.closed.honest
  have d := P.strong _ (P.closed.forger _ (P.efficient j))
  have e := P.complete
  simp only [Extractor.missWithState]; linarith

/-- The decoder that draws a state of the extractor, given the view. It need not be efficient. -/
def Extractor.guess {j : Fin u} (E : Extractor S j) : S.Decoder :=
  fun w y => (post E.planted w).bind fun st => E.decode st w y
theorem miss_guess {j : Fin u} (E : Extractor S j) : S.miss E.view j E.guess = E.missWithState := by
  have : E.view.bind (S.missTest j E.guess) false = (E.planted.bind fun p => S.missTest j (E.decode p.2) p.1) false := by
    rw [bind_apply_ex, bind_apply_ex, ← ex_post E.planted, Extractor.view]
    congr 1; funext w
    simp only [Merge.missTest_false]
    rw [ex_comm]
    congr 1; funext t
    rcases t with _ | ⟨σ, y⟩
    · simp only [Merge.right, ex_const]
    · rfl
  have a := toReal_false (E.view.bind (S.missTest j E.guess))
  rw [this, toReal_false] at a
  simp only [Merge.miss, Extractor.missWithState]; linarith

theorem short_le {κ β : ℝ} (h : KeysSpread S κ β) {D : PMF S.View}
    (hD : ∀ G : (Fin u → Γ.PK × Γ.SK) → ℝ≥0∞, (ex D fun w => G w.1) = ex (keys Γ u) G) (i : Fin u) :
    S.short D κ i ≤ β := by
  refine le_of_eq_of_le ?_ (h i)
  rw [Merge.short, toOuterMeasure_eq_ex, toOuterMeasure_eq_ex, ← ex_each_at u (fun _ => distr Γ.keygen) i]
  exact congrArg _ (hD fun k => Set.indicator {k : Γ.PK × Γ.SK | ¬ Spread Γ κ k.2 (S.msg i)} 1 (k i))
theorem view_keys {j : Fin u} (E : Extractor S j) (G : (Fin u → Γ.PK × Γ.SK) → ℝ≥0∞) :
    (ex E.view fun w => G w.1) = ex (keys Γ u) G := by
  rw [E.ex_view]; simp only [ex_const]

theorem hides_claim : HidesClaim (Γ := Γ) (u := u) := by
  intro S _ _ C E δ δ' φ ε κ β ζ P hH hK hκ hζ hsum
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simpa using Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := S.Y))
  let j₀ : Fin u := ⟨0, hu⟩
  refine count_claim S (E j₀).view (fun j => (E j).guess) κ β ζ hκ hζ (short_le hK (view_keys _)) fun j => ?_
  have a := (abs_apply_sub_le ((E j₀).view.bind (S.missTest j (E j).guess)) ((E j).view.bind (S.missTest j (E j).guess))
    true).trans ((statDist_bind_left _ _ _).trans (hH j₀ j))
  have b := miss_guess (E j)
  have c := state_decodes P j
  have d := (abs_le.1 a).2
  simp only [Merge.miss] at b ⊢; linarith

theorem trapdoor_claim : TrapdoorClaim (Γ := Γ) (u := u) := by
  intro S _ _ C E δ δ' φ κ β ζ₀ P hK hκ hζ hshort
  refine ⟨fun hH => ?_, ?_, state_decodes P⟩
  · exact absurd (hides_claim S C E δ δ' φ ζ₀ κ β _ P hH hK hκ hζ (by linarith)) (not_le.2 hshort)
  · by_contra h
    push Not at h
    choose d hd hm using h
    refine absurd (count_claim S S.real d κ β _ hκ hζ (short_le hK S.ex_real_keys) fun j => ?_) (not_le.2 hshort)
    have := real_le P j (P.closed.missTest j (d j) (hd j))
    have e := hm j
    simp only [Merge.chance, Merge.miss] at this e ⊢; linarith

theorem keys_65 (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) {L : ℕ} (h : L ≤ 1024)
    (S : Merge (mldsa H expandA full L) u) : KeysSpread S 25590 0 := fun i => by
  have : {k : (mldsa H expandA full L).PK × (mldsa H expandA full L).SK |
      ¬ Spread (mldsa H expandA full L) 25590 k.2 (S.msg i)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk => hk (spread_65 H expandA full h _ _)
  rw [this]; simp
theorem entropy_term (ζ : ℝ) : Real.binEntropy ζ / Real.log 2 ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two
theorem minBits_65 : 25589.95 ≤ minBits 25590 0 (1 / 2 ^ 19) := by
  have l2 := Real.log_two_gt_d9
  have m : min ((1 : ℝ) / 2 ^ 19) (1 / 2) = 1 / 2 ^ 19 := min_eq_left (by norm_num)
  have a : Real.log ((1 : ℝ) / 2 ^ 19)⁻¹ = 19 * Real.log 2 := by rw [one_div, inv_inv, Real.log_pow]; norm_num
  have b : Real.log (1 - (1 : ℝ) / 2 ^ 19)⁻¹ ≤ (1 - (1 : ℝ) / 2 ^ 19)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have c : Real.binEntropy (1 / 2 ^ 19) / Real.log 2 ≤ 0.001 := by
    rw [div_le_iff₀ (by linarith), Real.binEntropy, a]
    norm_num at b ⊢; linarith
  rw [minBits, m]; norm_num at c ⊢; linarith
theorem mldsa65_claim : Mldsa65Claim (u := u) := by
  intro H expandA full L S _ _ C E δ δ' φ ε hL P hH hs
  refine le_trans ?_ (hides_claim S C E δ δ' φ ε 25590 0 _ P hH (keys_65 H expandA full hL S) (by norm_num)
    (by norm_num) hs)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left minBits_65 (Nat.cast_nonneg u)
theorem mldsa65_trapdoor_claim : Mldsa65TrapdoorClaim (u := u) := by
  intro H expandA full L S _ _ C E δ δ' φ ρ hL P hs hu hρ hY
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have e0 : 0 ≤ δ + δ' + φ := le_trans ENNReal.toReal_nonneg (state_decodes P ⟨0, hu⟩)
  have y0 : 0 ≤ Real.logb 2 (Fintype.card S.Y) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := S.Y))
  have ρ0 : 0 ≤ ρ := by by_contra h; nlinarith [not_le.1 h]
  have t := entropy_term (min (0.9999 - 1.0345 * ρ + δ + δ' + φ) (1 / 2))
  have := trapdoor_claim S C E δ δ' φ 25590 0 (0.9999 - 1.0345 * ρ) P (keys_65 H expandA full hL S) (by norm_num)
    (by linarith) (hY.trans_lt (by
      rw [mul_comm]; refine mul_lt_mul_of_pos_left ?_ hu'
      rw [minBits]; norm_num at hs t ⊢; linarith))
  exact ⟨this.2.1, fun j => (this.2.2 j).trans hs⟩

end LowerBounds.Trapdoor
