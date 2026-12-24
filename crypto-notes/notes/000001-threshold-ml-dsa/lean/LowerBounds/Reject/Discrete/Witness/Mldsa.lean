import LowerBounds.Reject.Discrete.Witness.Cut
import LowerBounds.Reject.Discrete.Proof.Numbers
import LowerBounds.Reject.Discrete.Proof.Stock
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # The hypotheses can be met on the integers, and two of them cannot be dropped

With equal pieces and any distribution of ML-DSA-65's challenges:

* `witness`: for discrete Gaussian key parts at the hard pair `(1.41, 6.3)`, the local cut meets every hypothesis of
  `AttemptsMldsa65` and passes once in 250, 15,200 and 1,950,000 attempts at 9, 13 and 17 parties;
* `witness_stock`: for stock key parts it meets those of `AttemptsStockKeys` and passes once in 7,400, 6,000,000 and
  1.6 · 10^10 attempts;
* `control_checked`, `control_checked_stock`: with checked inputs in place of free ones, the joint cut passes once in 5, 11
  and 22 attempts at the hard pair, and once in 11, 31 and 90 for stock key parts;
* `control_narrow`: with key parts equal to 0 the test that always passes is key-free with no error. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Finset Function Common Gauss
open scoped ENNReal NNReal

variable {T : ℕ} {D : Type}

/-- `T` parties with equal pieces, and key coefficients from `χ₁` and `χ₂` on the two blocks. -/
def equal65 (T : ℕ) (σ₁ : ℝ) (χ₁ χ₂ : PMF ℤ) (data : PMF D) (c : D → Fin 256 → ℤ)
    (acc : D → (Fin T → State 11 256) → ℝ) : Model T 11 256 D where
  data := data
  chal d a b := if b ≤ a then c d (a - b) else -c d (a - b)
  width r := if r.val < 5 then σ₁ else 24500
  piece _ r := (if r.val < 5 then σ₁ else 24500) / √T
  key _ r := if r.val < 5 then χ₁ else χ₂
  acc := acc

/-- The local cut at level `g`. -/
def local65 (T : ℕ) (σ₁ : ℝ) (χ₁ χ₂ : PMF ℤ) (data : PMF D) (c : D → Fin 256 → ℤ) (g : ℝ) : Model T 11 256 D :=
  equal65 T σ₁ χ₁ χ₂ data c fun d x => ∏ j, min 1 (g * (equal65 T σ₁ χ₁ χ₂ data c fun _ _ => 0).ratio j d (x j))

/-- The joint cut at level `g`. -/
def joint65 (T : ℕ) (σ₁ : ℝ) (χ₁ χ₂ : PMF ℤ) (data : PMF D) (c : D → Fin 256 → ℤ) (g : ℝ) : Model T 11 256 D :=
  equal65 T σ₁ χ₁ χ₂ data c fun d x => min 1 (g * ∏ j, (equal65 T σ₁ χ₁ χ₂ data c fun _ _ => 0).ratio j d (x j))

variable {σ₁ : ℝ} {χ₁ χ₂ : PMF ℤ} {data : PMF D} {c : D → Fin 256 → ℤ} {acc : D → (Fin T → State 11 256) → ℝ}

theorem piecesOk_equal (hT : 0 < T) (hT' : T ≤ 100) (hσ : 30 ≤ σ₁) : (equal65 T σ₁ χ₁ χ₂ data c acc).PiecesOk := by
  have h0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : √T ≤ 10 := sqrt_le_iff.2 ⟨by norm_num, by norm_num; exact_mod_cast hT'⟩
  refine ⟨fun r => ?_, fun j r => ?_, fun r => ?_⟩
  · simp only [equal65]; split_ifs <;> linarith
  · simp only [equal65]; rw [le_div_iff₀ (sqrt_pos.2 h0)]; split_ifs <;> linarith
  · simp only [equal65, div_pow, sq_sqrt h0.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ h0.ne']

theorem mldsa65_equal (hT : 0 < T) (hT' : T ≤ 100) (hσ : 30 ≤ σ₁) (hc : ∀ d, IsChallenge (c d))
    (ht : (equal65 T σ₁ χ₁ χ₂ data c acc).TestOk) : Mldsa65 σ₁ (equal65 T σ₁ χ₁ χ₂ data c acc) :=
  ⟨ht, piecesOk_equal hT hT' hσ, rfl, fun d => ⟨c d, hc d, fun a b => by
    simp only [equal65, negacyclic]; split_ifs <;> simp⟩⟩

theorem hardKeys_equal : HardKeys (equal65 T σ₁ (gauss 6.3) (gauss 1.41) data c acc) := fun _ =>
  ⟨6.3, 1.41, by norm_num, le_rfl, hard_vertex, fun r => by simp only [equal65]; split_ifs <;> rfl⟩

/-- Tails no heavier than those of a Gaussian of variance `v`. -/
def Light (χ : PMF ℤ) (v : ℝ) : Prop := ∀ t : ℝ, mean χ (fun u => .ofReal (exp (t * u))) ≤ .ofReal (exp (t ^ 2 * v / 2))

theorem light_gauss {ρ : ℝ} (h : ρ ≠ 0) : Light (gauss ρ) (ρ ^ 2) := Common.Gauss.mgf_le h

theorem light_stock : Light (interval (-4) 8) (20 / 3) := fun t => by
  have a := tri_le 0 t
  have b := tri_le 0 (3 * t)
  simp only [zero_add, cosh_zero, triMean, sinh_zero, mul_zero, zero_div] at a b
  rw [stock_mgf]
  refine ENNReal.ofReal_le_ofReal ?_
  have := tri_pos (3 * t)
  calc _ ≤ (1 + 2 * 1) * exp (t ^ 2 / 3) * ((1 + 2 * 1) * exp ((3 * t) ^ 2 / 3)) / 9 := by gcongr
    _ = _ := by rw [show t ^ 2 * (20 / 3) / 2 = t ^ 2 / 3 + (3 * t) ^ 2 / 3 by ring, exp_add]; ring

theorem moment_equal (hT : 0 < T) (hT' : T ≤ 100) (hσ : 30 ≤ σ₁) (hc : ∀ d, IsChallenge (c d)) {v₁ v₂ : ℝ}
    (l₁ : Light χ₁ v₁) (l₂ : Light χ₂ v₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (s : ℕ) {y₁ y₂ X₁ X₂ : ℝ} (h₁ : 0 < y₁)
    (h₂ : 0 < y₂) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (a₁ : y₁ ≤ 1 - (s ^ 2 + s) * (v₁ / (σ₁ ^ 2 / T)) * 49 ^ 2)
    (a₂ : y₂ ≤ 1 - (s ^ 2 + s) * (v₂ / (24500 ^ 2 / T)) * 49 ^ 2) (b₁ : 1 ≤ y₁ ^ 128 * X₁ ^ 49)
    (b₂ : 1 ≤ y₂ ^ 128 * X₂ ^ 49) (j : Fin T) (d : D) :
    ∫⁻ x, ENNReal.ofReal ((equal65 T σ₁ χ₁ χ₂ data c acc).ratio j d x ^ (s + 1))
      ∂(equal65 T σ₁ χ₁ χ₂ data c acc).stateDist j ≤ ENNReal.ofReal (X₁ ^ 5 * X₂ ^ 6) := by
  set M := equal65 T σ₁ χ₁ χ₂ data c acc
  have hC : M.ChallengesOk 49 := challengesOk65 (M := equal65 T σ₁ χ₁ χ₂ data c fun _ _ => 0)
    (mldsa65_equal hT hT' hσ hc fun _ _ => ⟨le_rfl, zero_le_one⟩)
  let ρ : Fin T → Fin 11 → ℝ := fun _ r => if r.val < 5 then √v₁ else √v₂
  have hy0 : ∀ r : Fin 11, 0 < if r.val < 5 then y₁ else y₂ := fun r => by split_ifs; exacts [h₁, h₂]
  have hy : ∀ r : Fin 11, (if r.val < 5 then y₁ else y₂) ≤
      1 - (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * 49 ^ 2 := fun r => by
    simp only [M, ρ, equal65, div_pow, sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]
    split_ifs
    · rwa [sq_sqrt hv₁]
    · rwa [sq_sqrt hv₂]
  refine (Model.ratio_moment ρ j d (piecesOk_equal hT hT' hσ) (fun j r t => ?_) (by norm_num) hC s
    fun r => by linarith [hy r, hy0 r]).trans (ENNReal.ofReal_le_ofReal ?_)
  · simp only [ρ, equal65]
    split_ifs
    · rw [sq_sqrt hv₁]; exact l₁ t
    · rw [sq_sqrt hv₂]; exact l₂ t
  refine (prod_le_prod₀ (g := fun r => if r.val < 5 then X₁ else X₂)
    (fun r _ => rpow_nonneg ((hy0 r).le.trans (hy r)) _) fun r _ => rpow_le_of_pow (hy0 r) (hy r) ?_ ?_).trans ?_
  · split_ifs; exacts [hX₁, hX₂]
  · split_ifs; exacts [b₁, b₂]
  · rw [prod_ite, prod_const, prod_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
      show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]

theorem local_ok (hT : 0 < T) (hT' : T ≤ 100) (hσ : 30 ≤ σ₁) (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ} {s N : ℕ}
    (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ) (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal
      ((local65 T σ₁ χ₁ χ₂ data c g).ratio j d x ^ (s + 1)) ∂(local65 T σ₁ χ₁ χ₂ data c g).stateDist j ≤ .ofReal μ)
    (he : g ^ (s + 1) * μ / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - g ^ (s + 1) * μ)) (hN : 0 < N)
    (h0 : 0 ≤ g - g ^ (s + 1) * μ) (hp : 1 / (N : ℝ) ≤ (g - g ^ (s + 1) * μ) ^ T) :
    Mldsa65 σ₁ (local65 T σ₁ χ₁ χ₂ data c g) ∧ (local65 T σ₁ χ₁ χ₂ data c g).KeyFree (1 / 2 ^ 64) ∧
      1 / (N : ℝ≥0∞) ≤ (local65 T σ₁ χ₁ χ₂ data c g).passHonest := by
  obtain ⟨h1, h2, h3⟩ := Model.localCut (M := local65 T σ₁ χ₁ χ₂ data c g) (piecesOk_equal hT hT' hσ) hg hs
    (by norm_num) hμ0 (fun _ _ => rfl) hμ (error_le hs (by positivity) he)
  exact ⟨mldsa65_equal hT hT' hσ hc h1, h2, (one_div_le_ofReal hN hp).trans ((ENNReal.ofReal_pow h0 T).trans_le h3)⟩

theorem joint_ok (hT : 0 < T) (hT' : T ≤ 100) (hσ : 30 ≤ σ₁) (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ} {s N : ℕ}
    (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ) (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal
      ((joint65 T σ₁ χ₁ χ₂ data c g).ratio j d x ^ (s + 1)) ∂(joint65 T σ₁ χ₁ χ₂ data c g).stateDist j ≤ .ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - g ^ (s + 1) * μ ^ T)) (hN : 0 < N)
    (hp : 1 / (N : ℝ) ≤ g - g ^ (s + 1) * μ ^ T) :
    Mldsa65 σ₁ (joint65 T σ₁ χ₁ χ₂ data c g) ∧ (joint65 T σ₁ χ₁ χ₂ data c g).KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / (N : ℝ≥0∞) ≤ (joint65 T σ₁ χ₁ χ₂ data c g).passHonest := by
  obtain ⟨h1, h2, h3⟩ := Model.jointCut (M := joint65 T σ₁ χ₁ χ₂ data c g) (piecesOk_equal hT hT' hσ) hg hs
    (by norm_num) hμ0 (fun _ _ => rfl) hμ (error_le hs (by positivity) he)
  exact ⟨mldsa65_equal hT hT' hσ hc h1, h2, (one_div_le_ofReal hN hp).trans h3⟩

/-- What a witness or a control shows for hard key parts: the setting, a key-free proof and a pass rate. -/
def Meets (M : Model T 11 256 D) (keyFree : Model T 11 256 D → Prop) (N : ℕ) : Prop :=
  HardKeys M ∧ Mldsa65 124000 M ∧ keyFree M ∧ 1 / (N : ℝ≥0∞) ≤ M.passHonest

/-- The same for stock key parts, at the widest nonce on the first block. -/
def MeetsStock (M : Model T 11 256 D) (keyFree : Model T 11 256 D → Prop) (N : ℕ) : Prop :=
  StockKeys M ∧ Mldsa65 (2 ^ 19) M ∧ keyFree M ∧ 1 / (N : ℝ≥0∞) ≤ M.passHonest

/-- A stock coefficient, uniform on `[-4, 4]`. -/
abbrev stock : PMF ℤ := interval (-4) 8

/-- With equal pieces, key parts at the hard pair and any challenges `c`, the local cut meets the hypotheses, and passes
once in 250, 15,200 and 1,950,000 attempts. -/
theorem witness (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    Meets (local65 9 124000 (gauss 6.3) (gauss 1.41) data c 0.5429) (·.KeyFree (1 / 2 ^ 64)) 250 ∧
    Meets (local65 13 124000 (gauss 6.3) (gauss 1.41) data c 0.477) (·.KeyFree (1 / 2 ^ 64)) 15200 ∧
    Meets (local65 17 124000 (gauss 6.3) (gauss 1.41) data c 0.4267) (·.KeyFree (1 / 2 ^ 64)) 1950000 := by
  have l₁ := light_gauss (ρ := 6.3) (by norm_num)
  have l₂ := light_gauss (ρ := 1.41) (by norm_num)
  refine ⟨⟨hardKeys_equal, local_ok (s := 86) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc l₁ l₂ ?_ ?_ 86 (y₁ := 0.5826) (y₂ := 0.4645) (X₁ := 4.102) (X₂ := 7.412)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩,
    ⟨hardKeys_equal, local_ok (s := 72) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc l₁ l₂ ?_ ?_ 72 (y₁ := 0.5765) (y₂ := 0.4566) (X₁ := 4.216) (X₂ := 7.752)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩,
    ⟨hardKeys_equal, local_ok (s := 63) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc l₁ l₂ ?_ ?_ 63 (y₁ := 0.5751) (y₂ := 0.4549) (X₁ := 4.243) (X₂ := 7.828)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩⟩ <;> norm_num

/-- For stock key parts the local cut meets the hypotheses, and passes once in 7,400, 6,000,000 and 1.6 · 10^10
attempts. -/
theorem witness_stock (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    MeetsStock (local65 9 (2 ^ 19) stock stock data c 0.3723) (·.KeyFree (1 / 2 ^ 64)) 7400 ∧
    MeetsStock (local65 13 (2 ^ 19) stock stock data c 0.3015) (·.KeyFree (1 / 2 ^ 64)) 6000000 ∧
    MeetsStock (local65 17 (2 ^ 19) stock stock data c 0.2514) (·.KeyFree (1 / 2 ^ 64)) 16000000000 := by
  refine ⟨⟨fun _ _ => ite_self _, local_ok (s := 51) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc light_stock light_stock ?_ ?_ 51 (y₁ := 0.9986) (y₂ := 0.3635) (X₁ := 1.0037)
        (X₂ := 14.065) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩,
    ⟨fun _ _ => ite_self _, local_ok (s := 42) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc light_stock light_stock ?_ ?_ 42 (y₁ := 0.99863) (y₂ := 0.37392) (X₁ := 1.0036)
        (X₂ := 13.062) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩,
    ⟨fun _ _ => ite_self _, local_ok (s := 37) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc light_stock light_stock ?_ ?_ 37 (y₁ := 0.9986) (y₂ := 0.36261) (X₁ := 1.0037)
        (X₂ := 14.1531) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩⟩ <;> norm_num

/-- Under checked inputs, at the same hard pair, the joint cut passes once in 5, 11 and 22 attempts, more often than the
bound allows. -/
theorem control_checked (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    Meets (joint65 9 124000 (gauss 6.3) (gauss 1.41) data c 0.2032) (·.KeyFreeChecked (1 / 2 ^ 64)) 5 ∧
    Meets (joint65 13 124000 (gauss 6.3) (gauss 1.41) data c 0.0988) (·.KeyFreeChecked (1 / 2 ^ 64)) 11 ∧
    Meets (joint65 17 124000 (gauss 6.3) (gauss 1.41) data c 0.0474) (·.KeyFreeChecked (1 / 2 ^ 64)) 22 := by
  have l₁ := light_gauss (ρ := 6.3) (by norm_num)
  have l₂ := light_gauss (ρ := 1.41) (by norm_num)
  refine ⟨⟨hardKeys_equal, joint_ok (s := 43) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc l₁ l₂ ?_ ?_ 43 (y₁ := 0.8944) (y₂ := 0.8645) (X₁ := 1.339) (X₂ := 1.463)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩,
    ⟨hardKeys_equal, joint_ok (s := 31) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc l₁ l₂ ?_ ?_ 31 (y₁ := 0.92) (y₂ := 0.8974) (X₁ := 1.244) (X₂ := 1.327)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩,
    ⟨hardKeys_equal, joint_ok (s := 24) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc l₁ l₂ ?_ ?_ 24 (y₁ := 0.9367) (y₂ := 0.9188) (X₁ := 1.187) (X₂ := 1.248)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩⟩ <;> norm_num

/-- For stock key parts under checked inputs, the joint cut passes once in 11, 31 and 90 attempts, more often than
`AttemptsStockKeys` allows. -/
theorem control_checked_stock (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    MeetsStock (joint65 9 (2 ^ 19) stock stock data c 0.0934) (·.KeyFreeChecked (1 / 2 ^ 64)) 11 ∧
    MeetsStock (joint65 13 (2 ^ 19) stock stock data c 0.0325) (·.KeyFreeChecked (1 / 2 ^ 64)) 31 ∧
    MeetsStock (joint65 17 (2 ^ 19) stock stock data c 0.01112) (·.KeyFreeChecked (1 / 2 ^ 64)) 90 := by
  refine ⟨⟨fun _ _ => ite_self _, joint_ok (s := 28) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc light_stock light_stock ?_ ?_ 28 (y₁ := 0.99957) (y₂ := 0.80512) (X₁ := 1.0012)
        (X₂ := 1.7617) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩,
    ⟨fun _ _ => ite_self _, joint_ok (s := 21) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc light_stock light_stock ?_ ?_ 21 (y₁ := 0.99965) (y₂ := 0.83984) (X₁ := 1.001)
        (X₂ := 1.5777) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩,
    ⟨fun _ _ => ite_self _, joint_ok (s := 16) ?_ ?_ ?_ hc ?_ ?_ ?_
      (moment_equal ?_ ?_ ?_ hc light_stock light_stock ?_ ?_ 16 (y₁ := 0.99973) (y₂ := 0.87669) (X₁ := 1.0008)
        (X₂ := 1.4103) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩⟩ <;> norm_num

/-- With key parts equal to 0, the test that always passes meets the setting and is key-free with no error. -/
theorem control_narrow (hT : 0 < T) (hT' : T ≤ 100) (hσ : 30 ≤ σ₁) (data : PMF D) (c : D → Fin 256 → ℤ)
    (hc : ∀ d, IsChallenge (c d)) :
    Mldsa65 σ₁ (equal65 T σ₁ (PMF.pure 0) (PMF.pure 0) data c fun _ _ => 1) ∧
      (equal65 T σ₁ (PMF.pure 0) (PMF.pure 0) data c fun _ _ => 1).KeyFree 0 ∧
      (equal65 T σ₁ (PMF.pure 0) (PMF.pure 0) data c fun _ _ => 1).passHonest = 1 := by
  set M := equal65 T σ₁ (PMF.pure 0) (PMF.pure 0) data c fun _ _ => 1
  have ht : M.TestOk := fun _ _ => ⟨zero_le_one, le_rfl⟩
  refine ⟨mldsa65_equal hT hT' hσ hc ht, fun j B _ _ => ⟨fun _ _ z => M.mass j z, ?_⟩, ?_⟩
  · have hk : ∀ᵐ u ∂M.keyDist j, u = 0 := by
      refine Measure.ae_eq_pi (f := fun _ a => a) (f' := fun _ _ => 0) fun i => ?_
      simp only [M, equal65, ite_self]; simp [Filter.EventuallyEq, PMF.toMeasure_pure]
    have : ∀ d x, ∫⁻ u, ∑' z, ENNReal.ofReal (hell (M.passMass j d x u z) (M.mass j z)) ∂M.keyDist j = 0 := fun d x => by
      refine (lintegral_congr_ae (hk.mono fun u hu => ?_)).trans lintegral_zero
      have : M.mul d 0 = 0 := by funext i; simp [Model.mul]
      simp [hu, Model.passMass, Model.mass, this, hell, show M.acc d = fun _ => 1 from rfl]
    simp [Model.simError, Common.mean, this]
  · refine le_antisymm (Model.pass_le_one ht M.allowed_honest) (Gauss.Model.le_mean fun d => ?_)
    simp [Model.playDist_honest, show M.acc d = fun _ => 1 from rfl]

end LowerBounds.Reject.Discrete
