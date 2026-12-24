import Ml87.Glaze.Game.Statement.Forging
import Ml87.Glaze.Game.Proof.Signing.LongKey
import Ml87.Glaze.Game.Proof.Honest.Correct
import Ml87.Glaze.Common.Tools.Verify
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Game.Proof.Untested.ForgeKey` at the constants of ML-DSA-87.
/-! # The signer with the nonce zero signs under nearly all keys -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Forge
open Common hiding Vec
open Common.KeyOnly Common.Subgaussian JointTest Glaze.Game.Run Glaze.Game.Signing Classical Real
open Finset hiding image pi
open scoped ENNReal

/-- Each challenge leaves both parts short. -/
def Signs (s : Pair) : Prop :=
  (∀ o, size (scale (sampleInBall o) s.1) < 524288 - 120) ∧ ∀ o, size (scale (sampleInBall o) s.2) < 16128
/-- The signature, for a fixed hash. -/
def sigAt (H : Bytes → Out) (k : PK) (msg : Bytes) (s₁ : Common.Vec 7 ℤ) : Sig :=
  let ct := take 64 (H (muAt H k msg ++ w1Encode 0))
  ⟨ct, scale (sampleInBall (H ct)) (modq s₁), fun _ => false⟩
theorem reads_sign {M : Type → Type 1} [Monad M] {D : ∀ {α : Type}, M α → α → Prop} (r : Reads M D) {H} {hash : Bytes → M Out}
    (h : ∀ x, D (hash x) (H x)) (k : PK) (msg : Bytes) (s₁) : D (signZero hash k msg s₁) (sigAt H k msg s₁) :=
  r.bind (r.digest h k msg) (r.bind (r.bind (h _) (r.bind (h _) (r.pure _))) (r.pure _))
theorem accepted (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h : Signs s) (msg : Bytes) :
    accAt H (Public.pk (a, image a.2 s)) msg (sigAt H (Public.pk (a, image a.2 s)) msg s.1) := by
  have point (o : Out) : highBits (a.2.app (scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s)))) = 0 := by
    have e : a.2.app (scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s))) =
        0 + (scale (sampleInBall o) (modq (low (image a.2 s))) - modq (scale (sampleInBall o) s.2)) := by
      rw [verifier_point]
      simp only [image, app_scale, scale_add, modq_scale]
      abel
    have zero : decompose 0 = (0, 0) := by decide +kernel
    have low : lowBits 0 = 0 := funext fun i => congrArg Prod.snd zero
    have := size_sub (scale (sampleInBall o) (modq (Common.low (image a.2 s)))) (modq (scale (sampleInBall o) s.2))
    have := size_challenge_low o (image a.2 s)
    have := size_centred_modq (scale (sampleInBall o) s.2)
    have := h.2 o
    rw [e, highBits_stable (by rw [low, size_zero]; omega)]
    funext i
    simp [highBits_form, useHint_form, zero]
  refine ⟨⟨?_, ?_⟩, by simp [sigAt, Common.weight]⟩
  · rw [sigAt, ← modq_scale]
    exact (size_centred_modq _).trans_lt (h.1 _)
  · exact congrArg (fun w => take 64 (H (_ ++ w1Encode w))) ((congrFun highBits_fun _).symm.trans (point _)).symm

variable {X : Type} {P : PMF X} {n : ℕ} {f : X → Common.Vec n ℤ} {v : ℝ}
theorem trits (m : ℕ) : ∃ B : Finset (Fin m → ℤ), #B ≤ 3 ^ m ∧ ∀ c, c ∈ B ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ square c ≤ 60 :=
  ⟨{c ∈ Fintype.piFinset fun _ : Fin m => ({-1, 0, 1} : Finset ℤ) | square c ≤ 60},
    (card_filter_le ..).trans_eq (by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; rfl), fun c => by simp⟩
/-- A union over all challenges and places. -/
theorem all_tail (h : Proxy P (fun x i => (f x i : ℝ)) v) (hv : 0 ≤ v) (T : ℕ) (hT : 0 < T) {l : ℝ} (hl : 0 ≤ l) (e : v * (l ^ 2 * 60) / 2 - l * T ≤ -850) :
    mean P (fun x => ind ¬ ∀ o, size (scale (sampleInBall o) (f x)) < T) ≤ .ofReal (3 ^ 256 * (n * 256 * (2 * exp (-850)))) := by
  obtain ⟨B, card, mem⟩ := trits 256
  have one (a : Fin (n * 256) → ℝ) (ha : ∑ i, a i ^ 2 ≤ 60) : mean P (fun x => ind ((T : ℝ) ≤ ∑ i, a i * f x i)) ≤ .ofReal (exp (-850)) := by
    have k := h fun i => l * a i
    simp only [mul_assoc, mul_pow, ← mul_sum] at k
    refine (Gauss.chernoff _ (fun x => ∑ i, a i * (f x i : ℝ)) hl k).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_trans ?_ e)))
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (sq_nonneg l)) hv
    linarith
  have place (c) (hc : c ∈ B) (j : Fin (n * 256)) : mean P (fun x => ind ((T : ℝ) ≤ |((scale c (f x) j : ℤ) : ℝ)|)) ≤ .ofReal (2 * exp (-850)) := by
    obtain ⟨a, h1, h2⟩ := Lengths.exists_form c j
    have ha : ∑ i, a i ^ 2 ≤ 60 := by rw [h1, ← square_cast]; exact_mod_cast ((mem c).1 hc).2
    rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add (one a ha) (one (-a) (by simpa only [Pi.neg_apply, neg_sq] using ha))))
    simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib, h2] using le_abs.1 hx
  refine (mean_ind_mono _ fun x _ hx => ?_).trans ((mean_ind_exists_le B P fun c x => ∃ j ∈ univ, (T : ℝ) ≤ |((scale c (f x) j : ℤ) : ℝ)|).trans
    ((sum_le_card_nsmul _ _ _ fun c hc => (mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ _ fun j _ => place c hc j)).trans ?_))
  · obtain ⟨o, ho⟩ := not_forall.1 hx
    obtain ⟨j, hj⟩ := not_forall.1 (mt (size_lt_iff hT).2 ho)
    refine ⟨_, (mem _).2 ⟨sampleInBall_trit o, sampleInBall_square o⟩, j, mem_univ _, ?_⟩
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast not_lt.1 hj
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (by exact_mod_cast card) (by push_cast; rfl) (by positivity) (by positivity))
theorem rows_var : ∀ ρ ∈ rows, ρ.α₀.getD (ρ.N.choose (ρ.T - 1) * ρ.α) ≤ 130 := by decide +kernel
set_option exponentiation.threshold 900 in
theorem dealt_signs {ρ : Row} (h : ρ ∈ rows) : mean (deal ρ) (fun d => ind ¬ Signs d.secret) ≤ .ofReal (1 / 2 ^ 700) := by
  have v := Lengths.var_pos h
  have w : keyVar ρ ≤ 130 := by rw [keyVar]; exact_mod_cast rows_var ρ h
  obtain ⟨x₁, x₂, x₃⟩ := (by decide +kernel : ∀ ρ ∈ rows, ρ.width.1 = 1 ∧ 0 ≤ ρ.width.2 ∧ ρ.width.2 ≤ 1) ρ h
  have a : (ρ.width.1 : ℝ) ^ 2 * keyVar ρ ≤ 130 := by rwa [x₁, Rat.cast_one, one_pow, one_mul]
  have b : (ρ.width.2 : ℝ) ^ 2 * keyVar ρ ≤ 130 :=
    (mul_le_of_le_one_left v.le (pow_le_one₀ (by exact_mod_cast x₂) (by exact_mod_cast x₃))).trans w
  simp only [Signs, not_and_or]
  refine (mean_ind_or_le ..).trans ((add_le_add
    (all_tail (Lengths.first_proxy h) (by positivity) _ (by norm_num) (l := 0.01) (by norm_num) (by push_cast; linarith))
    (all_tail (Lengths.second_proxy h) (by positivity) _ (by norm_num) (l := 0.1) (by norm_num) (by push_cast; linarith))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have := Lengths.exp_neg_le 850
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at this ⊢
  generalize exp (-850 : ℝ) = x at this
  refine le_trans (b := 3 ^ 256 * (15 * 256 * (2 * 0.368 ^ 850))) ?_ (by norm_num)
  nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) 256]
theorem given_signs {ρ : Row} (h : ρ ∈ rows) {Δ : Dealer ρ} {r : ℝ} (s : Δ.Sound r) :
    mean (given (deal ρ) Δ.pass) (fun d => ind ¬ Signs d.secret) ≤ .ofReal (r / 2 ^ 700) := by
  have p : 0 < ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal :=
    ENNReal.toReal_nonneg.lt_of_ne fun e => by simpa [← e] using s.rate
  have e : ((deal ρ).toOuterMeasure {d | Δ.pass d})⁻¹ = .ofReal r := by
    rw [← ENNReal.ofReal_toReal (event_ne_top (deal ρ) {d | Δ.pass d}), ← ENNReal.ofReal_inv_of_pos p, inv_eq_of_mul_eq_one_right s.rate]
  refine ((ratioLe_given _ _).mean_le _).trans ((mul_le_mul' e.le (dealt_signs h)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul' (by positivity), mul_one_div]

end Glaze.Game.Untested.Proof.Forge
