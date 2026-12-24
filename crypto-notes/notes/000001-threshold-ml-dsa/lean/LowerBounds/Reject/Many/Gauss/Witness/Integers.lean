import LowerBounds.Reject.Many.Gauss.Main
import LowerBounds.Reject.Discrete.Witness.Mldsa
/-! # The premises can be met on the integers

Nine parties hold stock key parts and equal discrete Gaussian pieces. Each cuts its ratio of masses at each of eight
challenges, and the test chooses one challenge uniformly in secret. The proof is key-free within `2^-63` over choice and
response, and an attempt passes once in 7,400. -/
noncomputable section
namespace LowerBounds.Reject.Many.Gauss.Integers
open MeasureTheory Real Common Function Finset
open LowerBounds.Reject.Discrete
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
  obtain ⟨G, herr⟩ := h j B hB hj
  refine ⟨fun d x z => a * G d x z, ?_⟩
  have e : (thin N a).simError j B (fun d x z => a * G d x z) = ENNReal.ofReal a * N.simError j B G := by
    rw [Model.simError, Model.simError, mean, mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [mul_left_comm]
    simp_rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := a)), ← ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_mul ha, ← Reject.Gauss.hell_mul ha]
    have : ∀ x u z, (thin N a).passMass j d x u z = a * N.passMass j d x u z := fun x u z => mul_left_comm _ _ _
    simp_rw [this]; rfl
  rw [e, Model.passHonest, thin_pass N ha, thin_pass N ha, ← mul_max, mul_left_comm]
  exact mul_le_mul_right herr _

/-- Proofs for each challenge give a proof for all, at twice the error. -/
theorem keyFree_of_each (M : MModel T R n K D) {ε : ℝ} (h : ∀ k, (M.one k).KeyFree ε) : M.KeyFree (2 * ε) := by
  intro j B hB hj
  choose G herr using fun k => h k j B (fun i => hB i k) hj
  refine ⟨G, (sum_le_sum fun k _ => (herr k).trans (mul_le_mul_right (max_le_add_of_nonneg zero_le zero_le) _)).trans ?_⟩
  rw [← mul_sum, sum_add_distrib, ENNReal.ofReal_mul zero_le_two, mul_comm (ENNReal.ofReal 2), mul_assoc,
    ENNReal.ofReal_ofNat, two_mul]
  exact mul_le_mul_right (add_le_add (le_max_left _ _) (le_max_right _ _)) _

/-- Local cuts for stock key parts under each of eight challenges, with a uniform choice. -/
def cuts (data : PMF D) (c : Fin 8 → D → Fin 256 → ℤ) : MModel 9 11 256 8 D where
  data := data
  chal d k a b := if b ≤ a then c k d (a - b) else -c k d (a - b)
  width r := if r.val < 5 then 2 ^ 19 else 24500
  piece _ r := (if r.val < 5 then 2 ^ 19 else 24500) / √(9 : ℕ)
  key _ r := if r.val < 5 then interval (-4) 8 else interval (-4) 8
  acc d x k := 1 / 8 * (local65 9 (2 ^ 19) (interval (-4) 8) (interval (-4) 8) data (c k) 0.3723).acc d x

theorem cuts_one (data : PMF D) (c : Fin 8 → D → Fin 256 → ℤ) (k : Fin 8) : (cuts data c).one k =
    thin (local65 9 (2 ^ 19) (interval (-4) 8) (interval (-4) 8) data (c k) 0.3723) (1 / 8) := rfl

/-- The uniform choice meets the premises, and passes once in 7,400 attempts. -/
theorem uniform_choice (data : PMF D) (c : Fin 8 → D → Fin 256 → ℤ) (hc : ∀ k d, IsChallenge (c k d)) :
    (∀ d x, ∑ k, (cuts data c).acc d x k ≤ 1) ∧
    (∀ k, Mldsa65 (2 ^ 19) ((cuts data c).one k) ∧ StockKeys ((cuts data c).one k)) ∧
      (cuts data c).KeyFree (1 / 2 ^ 63) ∧ 1 / ((7400 : ℕ) : ℝ≥0∞) ≤ (cuts data c).passHonest := by
  have h := fun k => local_ok (T := 9) (σ₁ := 2 ^ 19) (χ₁ := interval (-4) 8) (χ₂ := interval (-4) 8) (data := data)
    (g := 0.3723) (s := 51) (N := 7400) (by norm_num) (by norm_num) (by norm_num) (hc k) (by norm_num) (by norm_num)
    (by norm_num) (moment_equal (by norm_num) (by norm_num) (by norm_num) (hc k) light_stock light_stock (by norm_num)
      (by norm_num) 51 (y₁ := 0.9986) (y₂ := 0.3635) (X₁ := 1.0037) (X₂ := 14.065) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : (0 : ℝ) ≤ 1 / 8 := by norm_num
  refine ⟨fun d x => (sum_le_sum (g := fun _ => (1 / 8 : ℝ)) fun k _ =>
      mul_le_of_le_one_right ha ((h k).1.1 d x).2).trans (by simp),
    fun k => ⟨⟨fun d x => ⟨mul_nonneg ha ((h k).1.1 d x).1,
      mul_le_one₀ (by norm_num) ((h k).1.1 d x).1 ((h k).1.1 d x).2⟩, (h k).1.2⟩, fun _ _ => ite_self _⟩, ?_, ?_⟩
  · rw [show (1 / 2 ^ 63 : ℝ) = 2 * (1 / 2 ^ 64) by norm_num]
    exact keyFree_of_each _ fun k => by rw [cuts_one]; exact thin_keyFree _ ha (h k).2.1
  · have hp : ∀ k, ENNReal.ofReal (1 / 8) * (1 / ((7400 : ℕ) : ℝ≥0∞)) ≤ ((cuts data c).one k).pass fun _ => honest :=
      fun k => by rw [cuts_one, thin_pass _ ha]; exact mul_le_mul_right (h k).2.2 _
    refine le_trans ?_ (sum_le_sum (s := univ) fun k _ => hp k)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast 8,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

end LowerBounds.Reject.Many.Gauss.Integers
