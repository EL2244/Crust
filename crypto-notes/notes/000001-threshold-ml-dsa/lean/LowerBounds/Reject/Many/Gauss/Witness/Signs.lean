import LowerBounds.Reject.Many.Gauss.Main
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # The premises can be met, and a choice among challenges does help

At ML-DSA-65's numbers, with equal pieces and key parts at the hard pair `(1.41, 6.3)`. Each party cuts its ratio of
densities at each challenge, and the test passes with challenge `k` with chance `a` times the product of the cuts.

* `uniform_choice`: with 256 challenges and `a = 1/256`, a uniform secret choice, nine parties meet each premise of
  `AttemptsMldsa65` and pass once in 270 attempts.
* `two_signs`, a control for the factor `K`: three parties offer one nonce to the challenges `c` and `-c`. A piece that
  is unlucky under one sign is lucky under the other, so the two chances can sum to at most 1 with `a = 0.89`. The test
  is key-free within `2^-64` and passes with chance at least 3/5. By `one_challenge`, no such test on one challenge
  passes with chance above 1/2. -/
noncomputable section
namespace LowerBounds.Reject.Many.Gauss
open MeasureTheory Real Common Function Finset
open LowerBounds.Reject.Gauss
open scoped ENNReal

variable {T R n K : ℕ} {D : Type}

/-- The test that passes `a` times as often. -/
def thin (N : Model T R n D) (a : ℝ) : Model T R n D := { N with acc := fun d x => a * N.acc d x }

theorem thin_pass (N : Model T R n D) {a : ℝ} (ha : 0 ≤ a) (B : Fin T → Strategy R n D) :
    (thin N a).pass B = ENNReal.ofReal a * N.pass B := by
  rw [Model.pass, Model.pass, mean, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← ENNReal.ofReal_mul ha]; rfl

theorem thin_keyFree (N : Model T R n D) {a ε : ℝ} (ha : 0 ≤ a) (h : N.KeyFree ε) : (thin N a).KeyFree ε := by
  intro j B hB hj
  obtain ⟨G, hG, herr⟩ := h j B hB hj
  refine ⟨fun d p => a * G d p, fun d => (hG d).const_mul a, ?_⟩
  have e : (thin N a).simError j B (fun d p => a * G d p) = ENNReal.ofReal a * N.simError j B G := by
    rw [Model.simError, Model.simError, mean, mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [mul_left_comm]
    simp_rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := a)), ← ENNReal.ofReal_mul ha, ← hell_mul ha]
    have : ∀ x u z, (thin N a).passDensity j d x u z = a * N.passDensity j d x u z := fun x u z =>
      mul_left_comm _ _ _
    simp_rw [this]; rfl
  rw [e, Model.passHonest, thin_pass N ha, thin_pass N ha, ← mul_max, mul_left_comm]
  exact mul_le_mul_right herr _

/-- Proofs for each challenge give a proof for all, at twice the error. -/
theorem keyFree_of_each (M : MModel T R n K D) {ε : ℝ} (h : ∀ k, (M.one k).KeyFree ε) : M.KeyFree (2 * ε) := by
  intro j B hB hj
  choose G hG herr using fun k => h k j B (fun i => hB i k) hj
  refine ⟨G, hG, (sum_le_sum fun k _ => (herr k).trans (mul_le_mul_right (max_le_add_of_nonneg zero_le zero_le) _)).trans ?_⟩
  rw [← mul_sum, sum_add_distrib, ENNReal.ofReal_mul zero_le_two, mul_comm (ENNReal.ofReal 2), mul_assoc,
    ENNReal.ofReal_ofNat, two_mul]
  exact mul_le_mul_right (add_le_add (le_max_left _ _) (le_max_right _ _)) _

/-- Local cuts at level `g` under each of the challenges `c k`, thinned by `a`. -/
def cuts (T : ℕ) (data : PMF D) (c : Fin K → D → Fin 256 → ℤ) (g a : ℝ) : MModel T 11 256 K D where
  data := data
  chal d k := negacyclic (c k d)
  width := width65
  share _ _ := 1 / T
  spread _ r := if r.val < 5 then 6.3 else 1.41
  acc d x k := a * (local65 T data (c k) g).acc d x

theorem cuts_ok {data : PMF D} {c : Fin K → D → Fin 256 → ℤ} (hT : 0 < T) (hc : ∀ k d, IsChallenge (c k d))
    {g a μ b : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hμ : ∀ k j d, ∫⁻ x, ENNReal.ofReal ((local65 T data (c k) g).ratio j d x ^ (s + 1))
      ∂(local65 T data (c k) g).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 65 * (g - g ^ (s + 1) * μ))
    (h0 : 0 ≤ g - g ^ (s + 1) * μ) (hb : b ≤ K * (a * (g - g ^ (s + 1) * μ) ^ T)) :
    (∀ k, Mldsa65 ((cuts T data c g a).one k)) ∧ (cuts T data c g a).KeyFree (1 / 2 ^ 64) ∧
      ENNReal.ofReal b ≤ (cuts T data c g a).passHonest := by
  have h := fun k => Model.localCut (M := local65 T data (c k) g) (ε := 1 / 2 ^ 65) (piecesOk_equal hT) hg hs
    (by norm_num) hμ0 (fun _ _ => rfl) (hμ k) (error_le hs (by positivity) he)
  refine ⟨fun k => mldsa65_equal (acc := fun d x => a * (local65 T data (c k) g).acc d x) hT (hc k) fun d =>
    ⟨((h k).1 d).1.const_mul a, fun x => ⟨mul_nonneg ha (((h k).1 d).2 x).1,
      mul_le_one₀ ha1 (((h k).1 d).2 x).1 (((h k).1 d).2 x).2⟩⟩, ?_, ?_⟩
  · rw [show (1 / 2 ^ 64 : ℝ) = 2 * (1 / 2 ^ 65) by norm_num]
    exact keyFree_of_each _ fun k => thin_keyFree (local65 T data (c k) g) ha (h k).2.1
  · refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast, ENNReal.ofReal_mul ha, ENNReal.ofReal_pow h0]
    refine le_trans (by simp) (sum_le_sum (s := univ) fun k _ =>
      (mul_le_mul_right (h k).2.2 (ENNReal.ofReal a)).trans (thin_pass (local65 T data (c k) g) ha _).ge)

theorem acc_local {data : PMF D} {c : D → Fin 256 → ℤ} {g : ℝ} (d : D) (x : Fin T → State 11 256) :
    (local65 T data c g).acc d x = ∏ j, min 1 (g * (equal65 T data c 6.3 1.41 fun _ _ => 0).ratio j d (x j)) := rfl

theorem cut_le_one {data : PMF D} {c : D → Fin 256 → ℤ} {g : ℝ} (hg : 0 ≤ g) (d : D) (x : Fin T → State 11 256) :
    0 ≤ (local65 T data c g).acc d x ∧ (local65 T data c g).acc d x ≤ 1 := by
  rw [acc_local]
  exact ⟨prod_nonneg fun j _ => le_min zero_le_one (mul_nonneg hg (Model.ratio_nonneg _ j d _)),
    prod_le_one₀ (fun j _ => le_min zero_le_one (mul_nonneg hg (Model.ratio_nonneg _ j d _))) fun _ _ => min_le_left _ _⟩

/-- A uniform secret choice among 256 challenges meets the premises, and passes once in 270 attempts. -/
theorem uniform_choice (data : PMF D) (c : Fin 256 → D → Fin 256 → ℤ) (hc : ∀ k d, IsChallenge (c k d)) :
    (∀ d x, ∑ k, (cuts 9 data c 0.538 (1 / 256)).acc d x k ≤ 1) ∧
    (∀ k, Mldsa65 ((cuts 9 data c 0.538 (1 / 256)).one k)) ∧ (cuts 9 data c 0.538 (1 / 256)).KeyFree (1 / 2 ^ 64) ∧
      ENNReal.ofReal (1 / 270) ≤ (cuts 9 data c 0.538 (1 / 256)).passHonest := by
  refine ⟨fun d x => (sum_le_sum (g := fun _ => (1 / 256 : ℝ)) fun k _ =>
    mul_le_of_le_one_right (by norm_num) (cut_le_one (by norm_num) d x).2).trans (by simp), ?_⟩
  refine cuts_ok (s := 86) ?_ hc ?_ ?_ ?_ ?_ ?_ (fun k => moment_equal ?_ (hc k) 86 (y₁ := 0.5826) (y₂ := 0.4645)
    (X₁ := 4.102) (X₂ := 7.412) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ <;> norm_num

theorem isChallenge_neg {c : Fin 256 → ℤ} (h : IsChallenge c) : IsChallenge (-c) :=
  ⟨fun k => by rcases h.1 k with e | e | e <;> simp [e], by simpa using h.2⟩

/-- The ratios of densities under `c` and under `-c` have a product of at most 1. -/
theorem ratio_mul_neg (hT : 0 < T) (data : PMF D) (c : D → Fin 256 → ℤ) (j : Fin T) (d : D) (s : State 11 256) :
    (equal65 T data c 6.3 1.41 fun _ _ => 0).ratio j d s *
      (equal65 T data (fun d => -c d) 6.3 1.41 fun _ _ => 0).ratio j d s ≤ 1 := by
  obtain ⟨u, y⟩ := s
  have e : ∀ i, (equal65 T data (fun d => -c d) 6.3 1.41 fun _ _ => 0).mul d u i =
      -(equal65 T data c 6.3 1.41 fun _ _ => 0).mul d u i := fun i => by
    simp only [Model.mul, equal65, negacyclic, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have v : ∀ r, (equal65 T data (fun d => -c d) 6.3 1.41 fun _ _ => 0).pieceVar j r =
      (equal65 T data c 6.3 1.41 fun _ _ => 0).pieceVar j r := fun _ => rfl
  rw [Model.ratio_eq _ j d (piecesOk_equal hT), Model.ratio_eq _ j d (piecesOk_equal hT), ← exp_add, exp_le_one_iff]
  simp only [e, v, neg_sq, neg_div, neg_mul, sum_neg_distrib]
  have : 0 ≤ ∑ i, (equal65 T data c 6.3 1.41 fun _ _ => 0).mul d u i ^ 2 /
      (equal65 T data c 6.3 1.41 fun _ _ => 0).pieceVar j i.1 := sum_nonneg fun i _ => by positivity
  linarith

/-- Three parties that choose in secret between `c` and `-c` meet the premises, and pass with chance at least 3/5. -/
theorem two_signs (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    (∀ d x, ∑ k, (cuts 3 data ![c, fun d => -c d] 0.7 0.89).acc d x k ≤ 1) ∧
    (∀ k, Mldsa65 ((cuts 3 data ![c, fun d => -c d] 0.7 0.89).one k)) ∧
    (cuts 3 data ![c, fun d => -c d] 0.7 0.89).KeyFree (1 / 2 ^ 64) ∧
      ENNReal.ofReal (3 / 5) ≤ (cuts 3 data ![c, fun d => -c d] 0.7 0.89).passHonest := by
  have hc' : ∀ (k : Fin 2) d, IsChallenge ((![c, fun d => -c d] : Fin 2 → D → Fin 256 → ℤ) k d) := fun k d => by
    fin_cases k
    exacts [hc d, isChallenge_neg (hc d)]
  refine ⟨fun d x => ?_, ?_⟩
  · have h1 := cut_le_one (T := 3) (data := data) (c := c) (g := 0.7) (by norm_num) d x
    have h2 := cut_le_one (T := 3) (data := data) (c := fun d => -c d) (g := 0.7) (by norm_num) d x
    have h3 : (local65 3 data c 0.7).acc d x * (local65 3 data (fun d => -c d) 0.7).acc d x ≤ (0.7 ^ 2) ^ 3 := by
      rw [acc_local, acc_local, ← prod_mul_distrib]
      refine (prod_le_prod₀ (g := fun _ => (0.7 : ℝ) ^ 2) (fun j _ => ?_) fun j _ => ?_).trans (by simp)
      · exact mul_nonneg (le_min zero_le_one (mul_nonneg (by norm_num) (Model.ratio_nonneg _ j d _)))
          (le_min zero_le_one (mul_nonneg (by norm_num) (Model.ratio_nonneg _ j d _)))
      · refine (mul_le_mul (min_le_right _ _) (min_le_right _ _)
          (le_min zero_le_one (mul_nonneg (by norm_num) (Model.ratio_nonneg _ j d _)))
          (mul_nonneg (by norm_num) (Model.ratio_nonneg _ j d _))).trans ?_
        have := ratio_mul_neg (by norm_num : 0 < 3) data c j d (x j)
        nlinarith
    rw [Fin.sum_univ_two]
    change 0.89 * (local65 3 data c 0.7).acc d x + 0.89 * (local65 3 data (fun d => -c d) 0.7).acc d x ≤ 1
    nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2)]
  · refine cuts_ok (s := 149) ?_ hc' ?_ ?_ ?_ ?_ ?_ (fun k => moment_equal ?_ (hc' k) 149 (y₁ := 0.5844) (y₂ := 0.4667)
      (X₁ := 4.07) (X₂ := 7.33) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ <;> norm_num

/-- With one challenge for each nonce, three parties pass with chance at most 1/2. -/
theorem one_challenge (N : Model 3 11 256 D) (h : Mldsa65 N) (hk : N.KeyFree (1 / 2 ^ 64)) :
    N.passHonest ≤ ENNReal.ofReal (1 / 2) := by
  refine attempts65 h hk (s := 1.7011) (κ := 0.28) (by norm_num) (by norm_num) (by norm_num)
    (by unfold level; norm_num) (by norm_num) ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Many.Gauss
