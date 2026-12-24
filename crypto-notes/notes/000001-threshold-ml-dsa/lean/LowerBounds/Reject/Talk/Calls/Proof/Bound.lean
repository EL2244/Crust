import LowerBounds.Reject.Talk.Calls.Proof.Fixed
/-! # The bounds with calls -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem discount_pos {τ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w) : 0 < discount n τ w :=
  prod_pos fun r _ => rpow_pos_of_pos (by
    have h1 := hw.2.2 r
    have h2 : 0 ≤ 2 * τ * w r := by have := hw.1 r; positivity
    rw [sub_pos, div_lt_one (h2.trans_lt h1)]; exact h1) _

/-- The shares kept by a set of parties that holds at most the fraction `β` of the variance. -/
theorem prod_kept_le {E : Type} {M : Gauss.Model T R n E} (h : M.PiecesOk) {τ b₀ K κ β : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ)
    (hw : Weights n τ w) (hW : M.Wide τ w b₀) (hK : 0 < K) (hκ : 0 < κ) (I : Finset (Fin T))
    (hβ : ∀ r, ∑ j ∈ I, M.share j r ≤ β) (hκb : κ ≤ level K * √(discount n τ w * (#I / β)) * b₀) :
    ∏ j ∈ I, M.kept j τ K κ w ≤ exp (-κ) ^ #I := by
  have hL := Gauss.level_pos hK
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hd := discount_pos hτ hw
  have hi := fun j => M.inverse_nonneg j hτ hw
  have hq : 0 < (#I : ℝ) / β := by
    by_contra h0
    rw [sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.1 h0))] at hκb
    simp at hκb; linarith
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hq
  have h1 : (κ / level K) ^ 2 ≤ discount n τ w * (#I / β) * b₀ ^ 2 := by
    rw [← sq_sqrt (show 0 ≤ discount n τ w * (#I / β) by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rwa [div_le_iff₀ hL, mul_comm, ← mul_assoc]
  have h2 : ∀ j, (κ / level K) ^ 2 * M.inverse j τ w ≤ exp (#I / β * (∑ r, w r * M.share j r) - 1) := fun j => by
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_left (Gauss.Model.inverse_le h hτ hw hb hW j) hq.le
    nlinarith [mul_le_mul_of_nonneg_right h1 (hi j)]
  have h3 : ∏ j ∈ I, (κ / level K) ^ 2 * M.inverse j τ w ≤ 1 := by
    refine (prod_le_prod₀ (fun j _ => mul_nonneg (sq_nonneg _) (hi j)) fun j _ => h2 j).trans ?_
    rw [← exp_sum, exp_le_one_iff, sum_sub_distrib, ← mul_sum, sum_comm]
    have : ∑ r, ∑ j ∈ I, w r * M.share j r ≤ β := by
      calc ∑ r, ∑ j ∈ I, w r * M.share j r ≤ ∑ r, w r * β :=
            sum_le_sum fun r _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hβ r) (hw.1 r)
        _ = β := by rw [← sum_mul, hw.2.1, one_mul]
    have := mul_le_mul_of_nonneg_left this hq.le
    rw [div_mul_cancel₀ _ hβ0] at this
    simpa using this
  have h4 : ∀ j, M.kept j τ K κ w = exp (-κ) * ((κ / level K) ^ 2 * M.inverse j τ w) ^ (κ / 2) := fun j => by
    rw [Gauss.Model.kept, mul_rpow (sq_nonneg _) (hi j), ← rpow_natCast, ← rpow_mul (by positivity), mul_assoc]
    congr 3; push_cast; ring
  simp_rw [h4]
  rw [prod_mul_distrib, prod_const, Real.finsetProd_rpow _ _ fun j _ => mul_nonneg (sq_nonneg _) (hi j)]
  exact mul_le_of_le_one_right (by positivity)
    (rpow_le_one (prod_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hi j)) h3 (by positivity))

namespace Calls
variable {P : Calls T R n J D Ω Msg C Γ} {τ ε b₀ K κ : ℝ} {w : Fin R → ℝ}

theorem pass_at_le_one (h : P.Ok) (d : D) : P.play.prod P.tapes {p | ∃ l k, P.Passes d p.1 p.2 l k} ≤ 1 := by
  have := Setting.prob_play h.1
  have := h.2.1
  have : IsProbabilityMeasure P.tapes := by unfold tapes; infer_instance
  exact prob_le_one

theorem pass_le_one (h : P.Ok) : P.pass ≤ 1 := by
  have := h.1.1
  exact (lintegral_mono (pass_at_le_one h)).trans (by simp)

theorem pass_le_count (h : P.Ok) {N : ℕ} {I : D → Fin N → Finset (Fin T)} (hI : P.Leaves I) :
    P.pass ≤ ENNReal.ofReal (N * J) := by
  by_cases h0 : ∃ d x γ l k, P.Passes d x γ l k
  · obtain ⟨d, x, γ, l, k, hp⟩ := h0
    obtain ⟨a, -⟩ := hI d x γ l k hp
    refine (pass_le_one h).trans (ENNReal.one_le_ofReal.2 ?_)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast a.pos) (by exact_mod_cast k.pos)
  · push Not at h0
    simp [pass, h0]

theorem NoEdge.leaves {I : Finset (Fin T)} (h : P.NoEdge I) : P.Leaves fun _ (_ : Fin 1) => I := by
  rintro d x γ l k ⟨⟨t, rfl⟩, -⟩
  exact ⟨0, fun c i hi j hj h1 h2 => h c i hi j hj ⟨d, x, γ, t, h1⟩ ⟨d, x, γ, t, h2⟩⟩

theorem kept_le (h : P.Premises τ ε b₀ K κ w) (hκ : 0 < κ) (hb : b₀ ≠ 0) (j : Fin T) :
    P.gauss.kept j τ K κ w ≤ P.kept τ b₀ K κ w j := by
  obtain ⟨-, hp, hτ, -, hw, hW, -, -, hK, -, -, -⟩ := h
  have hL := Gauss.level_pos hK
  have hi := P.gauss.inverse_nonneg j hτ hw
  have hd : 0 < discount n τ w * b₀ ^ 2 := mul_pos (discount_pos hτ hw) (sq_pos_of_ne_zero hb)
  have h1 : P.gauss.inverse j τ w ≤ (∑ r, w r * P.share j r) / (discount n τ w * b₀ ^ 2) := by
    rw [le_div_iff₀ hd, mul_comm]; exact Gauss.Model.inverse_le hp hτ hw hb hW j
  have h4 : P.gauss.kept j τ K κ w = exp (-κ) * ((κ / level K) ^ 2 * P.gauss.inverse j τ w) ^ (κ / 2) := by
    rw [Gauss.Model.kept, mul_rpow (sq_nonneg _) hi, ← rpow_natCast, ← rpow_mul (by positivity), mul_assoc]
    congr 3; push_cast; ring
  rw [h4, kept, mul_div_right_comm, ← div_pow]
  gcongr

/-- The general bound: `N` sets inside `B`, each of which keeps at most `b`. -/
theorem general [Countable Msg] [Countable C] (h : P.Premises τ ε b₀ K κ w) (hκ : 0 < κ) (hb₀ : b₀ ≠ 0) {N : ℕ}
    {I : D → Fin N → Finset (Fin T)} {B : Finset (Fin T)} (hB : ∀ d a, I d a ⊆ B) (hI : P.Leaves I)
    (hx : #B * gain ε K < 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ d a, ∏ j ∈ I d a, P.gauss.kept j τ K κ w / (1 - gain ε K) ≤ b) :
    P.pass ≤ ENNReal.ofReal (N * J * b / (1 - #B * gain ε K)) := by
  obtain ⟨hP, hp, hτ, hc, hw, hW, hε, hk, hK, hx1, -, hκ2⟩ := h
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have h1 : 0 < 1 - x := sub_pos.2 hx1
  have hη : 0 < x / (1 - x) := by positivity
  have hL := Gauss.level_pos hK
  have hkept : ∀ j, 0 ≤ P.gauss.kept j τ K κ w := fun j => by
    have := P.gauss.inverse_nonneg j hτ hw
    unfold Gauss.Model.kept; positivity
  have hl : (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  choose G hG herr using hk
  have := hP.1.1
  have main := mean_le P.data B (pass_at_le_one hP) (err := fun j => P.errorAt j (P.chance j) (G j))
    (fun j _ => Setting.measurable_errorAt hP.1 j (measurable_chance hP j) (hG j)) (b := N * J * b)
    (lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2) (by positivity) (by positivity) hε.le (by rwa [hl])
    (fun d => ?_) fun j _ => herr j
  · rwa [hl] at main
  refine (pass_at hP hp hτ hc hw (Gauss.Model.spread_ne hb₀ hW) hK hκ hκ2 hη hG d (hB d) (hI d)
    (b := ENNReal.ofReal b) fun a => ?_).trans (le_of_eq ?_)
  · rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept j)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (prod_congr rfl fun j _ => ?_)) (hb d a))
    field_simp; ring
  · rw [ENNReal.ofReal_mul (p := N * J) (by positivity), ENNReal.ofReal_mul (p := N) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The general bound by size. -/
theorem by_size [Countable Msg] [Countable C] (h : P.Premises τ ε b₀ K κ w) {N s : ℕ} {β : ℝ}
    {I : D → Fin N → Finset (Fin T)} {B : Finset (Fin T)} (hB : ∀ d a, I d a ⊆ B) (hI : P.Leaves I)
    (hx : #B * gain ε K < 1) (hs : ∀ d a, #(I d a) = s) (hβ : ∀ d a r, ∑ j ∈ I d a, P.share j r ≤ β)
    (hκb : κ ≤ level K * √(discount n τ w * (s / β)) * b₀) :
    P.pass ≤ ENNReal.ofReal (N * J * ((exp (-κ) / (1 - gain ε K)) ^ s / (1 - #B * gain ε K))) := by
  have ⟨hP, hp, hτ, hc, hw, hW, hε, hk, hK, hx1, hκ0, hκ2⟩ := h
  have hx0 := Gauss.gain_nonneg ε K
  have h1 : 0 < 1 - gain ε K := sub_pos.2 hx1
  have h2 : 0 < 1 - #B * gain ε K := sub_pos.2 hx
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine (pass_le_count hP hI).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) ?_))
    rw [one_le_div h2, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div h1).2 (by linarith)))
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  rw [← mul_div_assoc]
  refine general h hκ hb hB hI hx (by positivity) fun d a => ?_
  rw [prod_div_distrib, prod_const, div_pow, hs d a]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← hs d a]
  exact prod_kept_le hp hτ hw hW hK hκ _ (hβ d a) (by rwa [hs d a])

end Calls

theorem fixedGraph_holds : FixedGraph := by
  intro T R n D Ω Msg C Γ _ _ _ _ _ P τ ε b₀ K κ w I h hb hI hx
  have ⟨hP, hp, hτ, hc, hw, hW, hε, hk, hK, hx1, hκ0, hκ2⟩ := h
  have hx0 := Gauss.gain_nonneg ε K
  have h1 : 0 < 1 - gain ε K := sub_pos.2 hx1
  have h2 : 0 < 1 - #I * gain ε K := sub_pos.2 hx
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine (Calls.pass_le_one hP).trans (ENNReal.one_le_ofReal.2 ?_)
    simp only [Calls.kept, neg_zero, exp_zero, zero_div, rpow_zero, mul_one, prod_const]
    rw [one_le_div h2]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div h1).2 (by linarith)))
  have hL := Gauss.level_pos hK
  have hkept : ∀ j, 0 ≤ P.gauss.kept j τ K κ w := fun j => by
    have := P.gauss.inverse_nonneg j hτ hw
    unfold Gauss.Model.kept; positivity
  have main := Calls.general h hκ hb (fun _ _ => Subset.refl I) hI.leaves hx
    (b := ∏ j ∈ I, P.kept τ b₀ K κ w j / (1 - gain ε K))
    (prod_nonneg fun j _ => div_nonneg ((hkept j).trans (Calls.kept_le h hκ hb j)) h1.le) fun _ _ =>
      prod_le_prod₀ (fun j _ => div_nonneg (hkept j) h1.le) fun j _ =>
        div_le_div_of_nonneg_right (Calls.kept_le h hκ hb j) h1.le
  simpa only [Nat.cast_one, one_mul] using main

theorem fixedGraphSize_holds : FixedGraphSize := by
  intro T R n D Ω Msg C Γ _ _ _ _ _ P τ ε b₀ K κ β w I h hI hx hβ hκb
  simpa only [Nat.cast_one, one_mul] using
    Calls.by_size h (fun _ _ => Subset.refl I) hI.leaves hx (fun _ _ => rfl) (fun _ _ => hβ) hκb

theorem chosenCalls_holds : ChosenCalls := by
  intro T R n J N s D Ω Msg C Γ _ _ _ _ _ P τ ε b₀ K κ β w I h hI hx hs hβ hκb
  simpa only [card_univ, Fintype.card_fin] using
    Calls.by_size h (B := univ) (fun _ _ => subset_univ _) hI (by simpa using hx) hs hβ hκb

end LowerBounds.Reject.Talk
