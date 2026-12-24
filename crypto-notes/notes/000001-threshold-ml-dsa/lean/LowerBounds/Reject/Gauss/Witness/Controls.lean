import LowerBounds.Reject.Gauss.Witness.Local
/-! # Controls on the count at 17 parties

At 17 parties the count of `AttemptsMldsa65` and `AttemptsLocal` is 60,000. Each control changes one premise, and a local cut then passes
more often, for any distribution of challenges. Its proof is key-free under free inputs, which covers honest play
(`Model.KeyFree.checked`).

* `control_whole_width`: the shares of the variance need not sum to 1, and each piece is as wide as the reference nonce. One attempt in
  28 passes.
* `control_hidden`: only the five polynomials on `s₁` show, for key parts at the hard pair `(2.58, 2.58)`, about the deviations of a
  stock key. One attempt in 58 passes.
* `control_error`: the error is `2^-44` in place of `2^-64`. One attempt in 37,200 passes.
* `control_three_quarters`: key parts have three quarters of the deviations of the hard pair `(1.41, 6.3)`. One attempt in
  45,300 passes. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Finset Function Common
open scoped ENNReal NNReal

variable {D : Type} {T R : ℕ}

/-- `T` parties with equal pieces, at the widths `σ` of the nonce and the deviations `ρ` of a key part. -/
def equalAt (T : ℕ) (data : PMF D) (c : D → Fin 256 → ℤ) (σ ρ : Fin R → ℝ) (acc : D → (Fin T → State R 256) → ℝ) :
    Model T R 256 D where
  data := data
  chal d := negacyclic (c d)
  width := σ
  share _ _ := 1 / T
  spread _ := ρ
  acc := acc

/-- The local cut at level `g`. -/
def cutAt (T : ℕ) (data : PMF D) (c : D → Fin 256 → ℤ) (σ ρ : Fin R → ℝ) (g : ℝ) : Model T R 256 D :=
  equalAt T data c σ ρ fun d x => ∏ j, min 1 (g * (equalAt T data c σ ρ fun _ _ => 0).ratio j d (x j))

/-- A local test with a key-free proof of error `ε` under free inputs that passes at least once in `N` attempts. -/
def Passes (M : Model T R 256 D) (ε : ℝ) (N : ℕ) : Prop :=
  M.TestOk ∧ M.Local ∧ M.KeyFree ε ∧ 1 / (N : ℝ≥0∞) ≤ M.passHonest

/-- The deviations `ρ₁` and `ρ₂` on the two blocks. -/
def blocks (ρ₁ ρ₂ : ℝ) (r : Fin 11) : ℝ := if r.val < 5 then ρ₁ else ρ₂

variable {data : PMF D} {c : D → Fin 256 → ℤ} {σ ρ : Fin R → ℝ}

theorem piecesOk_cutAt (hT : 0 < T) (hσ : ∀ r, 0 < σ r) (g : ℝ) : (cutAt T data c σ ρ g).PiecesOk := by
  have : (0 : ℝ) < T := by exact_mod_cast hT
  exact ⟨hσ, fun j r => one_div_pos.2 this, fun r => by simp [cutAt, equalAt, this.ne']⟩

theorem cutAt_passes (hT : 0 < T) (hc : ∀ d, IsChallenge (c d)) (hσ : ∀ r, 0 < σ r) {g μ ε : ℝ} {s N : ℕ} (y X : Fin R → ℝ)
    (hy0 : ∀ r, 0 < y r) (hX : ∀ r, 0 ≤ X r) (hy : ∀ r, y r ≤ 1 - (s ^ 2 + s) * (ρ r ^ 2 / (1 / T * σ r ^ 2)) * 49 ^ 2)
    (hyX : ∀ r, 1 ≤ y r ^ 128 * X r ^ 49) (hμ : ∏ r, X r = μ) (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε)
    (he : g ^ (s + 1) * μ / (2.7182818283 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) (hN : 0 < N)
    (h0 : 0 ≤ g - g ^ (s + 1) * μ) (hp : 1 / (N : ℝ) ≤ (g - g ^ (s + 1) * μ) ^ T) :
    Passes (cutAt T data c σ ρ g) ε N := by
  have hP := piecesOk_cutAt (data := data) (c := c) (ρ := ρ) hT hσ g
  have hμ0 : 0 ≤ μ := hμ ▸ prod_nonneg fun r _ => hX r
  have hS : (cutAt T data c σ ρ g).ChallengesShort 49 :=
    short_equal (T := T) (data := data) (ρ₁ := 0) (ρ₂ := 0) (acc := fun _ _ => 0) hc
  obtain ⟨h1, h2, h3⟩ := Model.localCut (M := cutAt T data c σ ρ g) hP hg hs hε hμ0 (fun _ _ => rfl)
    (fun j d => (Model.ratio_moment _ j d hP (by norm_num) hS s fun r => by
        have := hy r; have := hy0 r; simp only [cutAt, equalAt]; linarith).trans (ENNReal.ofReal_le_ofReal <| by
      rw [← hμ]
      exact prod_le_prod₀ (fun r _ => rpow_nonneg ((hy0 r).le.trans (hy r)) _) fun r _ =>
        rpow_le_of_pow (hy0 r) (hy r) (hX r) (hyX r)))
    (error_le hs (by positivity) he)
  exact ⟨h1, ⟨fun j d s => min 1 (g * (equalAt T data c σ ρ fun _ _ => 0).ratio j d s),
      fun j d => ⟨measurable_const.min (measurable_const.mul (Model.measurable_ratio _ j d)),
        fun s => ⟨le_min zero_le_one (mul_nonneg hg (Model.ratio_nonneg _ j d s)), min_le_left _ _⟩⟩, fun _ _ => rfl⟩,
    h2, (one_div_le_ofReal hN hp).trans ((ENNReal.ofReal_pow h0 T).trans_le h3)⟩

/-- The claims read widths and shares only through the variances of the pieces. -/
theorem Passes.of_pieceVar {M : Model T R 256 D} {ε : ℝ} {N : ℕ} (h : Passes M ε N) (σ : Fin R → ℝ) (α : Fin T → Fin R → ℝ)
    (hv : ∀ j r, α j r * σ r ^ 2 = M.share j r * M.width r ^ 2) : Passes { M with width := σ, share := α } ε N := by
  set M' : Model T R 256 D := { M with width := σ, share := α }
  have e : ∀ j r, M'.pieceVar j r = M.pieceVar j r := fun j r => congrArg Real.toNNReal (hv j r)
  have e1 : ∀ j, M'.stateDist j = M.stateDist j := fun j => by
    simp only [Model.stateDist, Model.pieceDist, e]; rfl
  have e2 : ∀ j y, M'.pieceDensity j y = M.pieceDensity j y := fun j y => by simp only [Model.pieceDensity, e]
  have e3 : ∀ B d, M'.playDist B d = M.playDist B d := fun B d => by simp only [Model.playDist, e1]
  have e4 : ∀ B, M'.pass B = M.pass B := fun B => by simp only [Model.pass, e3]; rfl
  have e5 : ∀ j B G, M'.simError j B G = M.simError j B G := fun j B G => by
    simp only [Model.simError, Model.passDensity, e2, e3]; rfl
  refine ⟨h.1, h.2.1, fun j B hB hj => ?_, by simpa only [Model.passHonest, e4] using h.2.2.2⟩
  simpa only [Model.passHonest, e4, e5] using h.2.2.1 j B (fun i d => by simpa only [e1] using hB i d) hj

theorem log_slope {x y : ℝ} {p q : ℕ} (hx : 0 < x) (h : x ^ q ≤ y ^ p) : q * log x ≤ p * log y := by
  rw [← log_pow, ← log_pow]; exact log_le_log (by positivity) h

/-- A point lies on or above the line through `(a, b)` and `(a', b')`, in logarithms, if a slope `-p/q` lies between. -/
theorem above_of_slope {a b a' b' x y : ℝ} {p q : ℕ} (ha : 0 < a) (haa : a ≤ a') (hb : 0 < b) (hb' : 0 < b') (hx : 0 < x)
    (hy : 0 < y) (hq : 0 < q) (h2 : (b / y) ^ q ≤ (x / a) ^ p)
    (h1 : (a ≤ x ∧ (a' / a) ^ p ≤ (b / b') ^ q) ∨ (x ≤ a ∧ (b / b') ^ q ≤ (a' / a) ^ p)) :
    (log b' - log b) * (log x - log a) ≤ (log y - log b) * (log a' - log a) := by
  have ha' : 0 < a' := ha.trans_le haa
  have e2 := log_slope (by positivity) h2
  rw [log_div hb.ne' hy.ne', log_div hx.ne' ha.ne'] at e2
  have y0 : 0 ≤ log a' - log a := sub_nonneg.2 (log_le_log ha haa)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_of_mul_le_mul_left ?_ hq'
  rcases h1 with ⟨h, h1⟩ | ⟨h, h1⟩
  · have e1 := log_slope (by positivity) h1
    rw [log_div hb.ne' hb'.ne', log_div ha'.ne' ha.ne'] at e1
    nlinarith [mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 (log_le_log ha h)), mul_le_mul_of_nonneg_right e2 y0]
  · have e1 := log_slope (by positivity) h1
    rw [log_div hb.ne' hb'.ne', log_div ha'.ne' ha.ne'] at e1
    nlinarith [mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 (log_le_log hx h)), mul_le_mul_of_nonneg_right e2 y0]

theorem hard_stock : Hard 2.58 2.58 := by
  intro i
  fin_cases i
  · exact above_of_slope (a := 1) (b := 11.2) (a' := 1.41) (b' := 6.3) (p := 8) (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact above_of_slope (a := 1.41) (b := 6.3) (a' := 2) (b' := 3.7) (p := 3) (q := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · change (log 2.57 - log 3.7) * (log 2.58 - log 2) ≤ (log 2.58 - log 3.7) * (log 2.58 - log 2)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (log_le_log (by norm_num) (by norm_num)) _)
      (sub_nonneg.2 (log_le_log (by norm_num) (by norm_num)))
  · change (log 1.63 - log 2.57) * (log 2.58 - log 2.58) ≤ (log 2.58 - log 2.57) * (log 4 - log 2.58)
    rw [sub_self, mul_zero]
    exact mul_nonneg (sub_nonneg.2 (log_le_log (by norm_num) (by norm_num)))
      (sub_nonneg.2 (log_le_log (by norm_num) (by norm_num)))
  · exact above_of_slope (a := 4) (b := 1.63) (a' := 8) (b' := 0.83) (p := 1) (q := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact above_of_slope (a := 8) (b := 0.83) (a' := 16) (b' := 0.455) (p := 1) (q := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem prod_blocks (a b : ℝ) : ∏ r, blocks a b r = a ^ 5 * b ^ 6 := by
  unfold blocks
  rw [prod_ite, prod_const, prod_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
    show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]

theorem hardKeys_cutAt (hc : ∀ d, IsChallenge (c d)) (σ : Fin 11 → ℝ) (g : ℝ) :
    HardKeys (cutAt 17 data c σ (blocks 6.3 1.41) g) :=
  (mldsa65_equal (T := 17) (data := data) (acc := fun _ _ => 0) (by norm_num) hc
    fun _ => ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩).2.2.2.2

theorem width65_pos (r : Fin 11) : 0 < width65 r := by unfold width65; split_ifs <;> norm_num

/-- **Local pieces are needed.** If each piece has the whole variance of the reference nonce, one attempt in 28 passes. -/
theorem control_whole_width (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Model 17 11 256 D, M.data = data ∧ (∀ d, M.chal d = negacyclic (c d)) ∧ M.width = width65 ∧
      (∀ j r, M.share j r = 1) ∧ HardKeys M ∧ Passes M (1 / 2 ^ 64) 28 := by
  have e : ∀ r, 1 / ((17 : ℕ) : ℝ) * (√17 * width65 r) ^ 2 = width65 r ^ 2 := fun r => by
    rw [mul_pow, sq_sqrt (by norm_num)]; push_cast; ring
  have h : Passes (cutAt 17 data c (fun r => √17 * width65 r) (blocks 6.3 1.41) 0.8234) (1 / 2 ^ 64) 28 := by
    refine cutAt_passes (s := 252) (by norm_num) hc (fun r => by have := width65_pos r; positivity)
      (blocks 0.6048 0.4929) (blocks 3.72 6.348) ?_ ?_ (fun r => by
        rw [e]; unfold blocks width65; split_ifs <;> norm_num) ?_ (prod_blocks _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 3 intro r; unfold blocks; split_ifs <;> norm_num
    all_goals norm_num
  have h' := h.of_pieceVar width65 (fun _ _ => 1) fun _ r => (one_mul _).trans (e r).symm
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, h'⟩
  exacts [rfl, fun _ => rfl, rfl, fun _ _ => rfl, hardKeys_cutAt (data := data) hc width65 0.8234]

/-- **The opened commitment is needed.** If only the five polynomials on `s₁` show, one attempt in 58 passes on key parts at
the hard pair `(2.58, 2.58)`. -/
theorem control_hidden (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    Hard 2.58 2.58 ∧ ∃ M : Model 17 5 256 D, M.data = data ∧ M.PiecesOk ∧ (∀ r, M.width r = 124000) ∧
      (∀ d, M.chal d = negacyclic (c d)) ∧ (∀ j r, M.spread j r = 2.58) ∧ Passes M (1 / 2 ^ 64) 58 := by
  refine ⟨hard_stock, cutAt 17 data c (fun _ => 124000) (fun _ => 2.58) 0.788, rfl, piecesOk_cutAt (by norm_num) (fun _ => by norm_num) _,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, cutAt_passes (s := 189) (μ := 13.873 ^ 5) (by norm_num) hc
      (fun _ => by norm_num) (fun _ => 0.3654) (fun _ => 13.873) ?_ ?_ ?_ ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  iterate 4 intro r; norm_num
  all_goals norm_num

/-- **The size of the error matters.** At the error `2^-44` one attempt in 37,200 passes. -/
theorem control_error (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Model 17 11 256 D, M.data = data ∧ (∀ d, M.chal d = negacyclic (c d)) ∧ Mldsa65 M ∧
      Passes M (1 / 2 ^ 44) 37200 := by
  have h : Passes (cutAt 17 data c width65 (blocks 6.3 1.41) 0.5385) (1 / 2 ^ 44) 37200 := by
    refine cutAt_passes (s := 56) (by norm_num) hc width65_pos (blocks 0.6636 0.5684) (blocks 2.919 4.375) ?_ ?_ ?_ ?_
      (prod_blocks _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 2 intro r; unfold blocks; split_ifs <;> norm_num
    · intro r; unfold blocks width65; split_ifs <;> norm_num
    · intro r; unfold blocks; split_ifs <;> norm_num
    all_goals norm_num
  exact ⟨_, rfl, fun _ => rfl, ⟨h.1, piecesOk_cutAt (by norm_num) width65_pos _, rfl, fun d => ⟨c d, hc d, rfl⟩, hardKeys_cutAt hc _ _⟩, h⟩

/-- **The line of hard pairs matters.** On key parts of three quarters of the hard pair `(1.41, 6.3)`, one attempt in 45,300
passes. -/
theorem control_three_quarters (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Model 17 11 256 D, M.data = data ∧ M.PiecesOk ∧ M.width = width65 ∧ (∀ d, M.chal d = negacyclic (c d)) ∧
      (∀ j, M.spread j = blocks (3 / 4 * 6.3) (3 / 4 * 1.41)) ∧ Passes M (1 / 2 ^ 64) 45300 := by
  refine ⟨cutAt 17 data c width65 (blocks (3 / 4 * 6.3) (3 / 4 * 1.41)) 0.5323, rfl,
    piecesOk_cutAt (by norm_num) width65_pos _, rfl, fun _ => rfl, fun _ => rfl,
    cutAt_passes (s := 83) (by norm_num) hc width65_pos (blocks 0.5868 0.4698) (blocks 4.025 7.196) ?_ ?_ ?_ ?_
      (prod_blocks _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  iterate 2 intro r; unfold blocks; split_ifs <;> norm_num
  · intro r; unfold blocks width65; split_ifs <;> norm_num
  · intro r; unfold blocks; split_ifs <;> norm_num
  all_goals norm_num

end LowerBounds.Reject.Gauss
