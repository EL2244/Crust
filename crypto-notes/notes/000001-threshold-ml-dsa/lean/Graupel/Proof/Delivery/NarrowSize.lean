import Graupel.Proof.Delivery.IdealSpec
import Graupel.Proof.Delivery.NarrowBall
import Graupel.Proof.Delivery.NarrowTop
import Graupel.Proof.Delivery.ZTailNonce
open Common Graupel.Proof Graupel.Proof.Games
/-! # Graupel: the tail of the second part by the size of the committee

The moments of the nonce, the noise of n signers and c (s2 - t0) multiply, at any slope l. At rank 0 the challenge is one
value of SampleInBall, so the union over 16 candidates drops out. -/
noncomputable section
namespace Graupel.Luck.Tail
open Classical Finset Real Common Graupel.Luck.Ideal
open Common (mean ind mean_mono mean_mul mean_sum mean_add mean_comm mean_bind' mean_pure' mean_map)
open Graupel.Luck.ZTail (nonce_mgf nonceProxy)
open Shared.Mldsa.Sib3 (ball)
open scoped ENNReal
attribute [local irreducible] Shared.Mldsa.Sib3.ball
variable {S : Finset Party} {n : ℕ} (k : Fin 7) {s : Pair} (t : Vec 6 Fq)

/-- The variance proxy of a coordinate of the second part, for n signers. -/
def narrowProxy (n : ℕ) : ℝ := 207665376 + n * 1729333 + 49 * 4100 ^ 2
/-- The tail of the second part at one value of SampleInBall, at the slope that is best for n signers. -/
def narrowOne (n : ℕ) : ℝ := 3076 * exp (-(227900 ^ 2 / (2 * narrowProxy n)))
theorem proxy_pos (n : ℕ) : 1031355376 ≤ narrowProxy n := by
  have : (0 : ℝ) ≤ n * 1729333 := by positivity
  rw [narrowProxy]; linarith
/-- The moment of the nonce and the noise together, for up to n signers. -/
theorem clear_mgf' (hS : #S ≤ n) (hs : s ∈ testedKey.support) {c : Challenge} (hc : c ∈ ball 49) (i) {l : ℝ}
    (hl : |l| ≤ 1 / 3000) :
    mean (unif Residues) (fun φ => mean (unif (Party → Use.Coins .narrowNoise)) fun u =>
      .ofReal (exp (l * narrowClear S (nonce (plainBlock φ) k) u c s t i))) ≤
    .ofReal (1.00001 * exp (l ^ 2 * (207665376 + n * 1729333) / 2) * exp (l * (∑ m, c m * factor (rest s t) i m : ℤ))) := by
  have split (φ : Residues) (u : Party → Use.Coins .narrowNoise) :
      ENNReal.ofReal (exp (l * narrowClear S (nonce (plainBlock φ) k) u c s t i)) =
        .ofReal (exp (l * (∑ m, c m * factor (rest s t) i m : ℤ))) *
          .ofReal (exp (l * lift * nonceCoefficient (Plan.blockOf φ) k (i.divNat.natAdd 5) i.modNat)) *
          .ofReal (exp (l * ∑ j ∈ S, (Noise.narrow.value (u j i) : ℝ) / 2 ^ Noise.narrow.bits)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← exp_add, ← exp_add, narrowClear,
      centred_eq hc hs]
    have : (scaledNonce (nonce (plainBlock φ) k)).2 i =
      lift * nonceCoefficient (Plan.blockOf φ) k (i.divNat.natAdd 5) i.modNat := rfl
    rw [this]; congr 2; ring
  have small : |l * lift| ≤ 1 / 3000 := by
    rw [abs_mul, abs_of_nonneg lift_mem.1]; nlinarith [lift_mem.1, lift_mem.2, abs_nonneg l]
  simp only [split, mean_mul]
  refine (mean_mono _ fun φ _ => mul_le_mul' le_rfl (noise_mgf .narrow S i l)).trans ?_
  simp only [mul_right_comm _ _ (ENNReal.ofReal (1.00001 * _)), mean_mul]
  refine (mul_le_mul' le_rfl (nonce_mgf k _ _ small)).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_comm, mul_assoc 1.00001,
    ← exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
    (exp_pos _).le)
  have a : (#S : ℝ) * variance .narrow ≤ n * 1729333 :=
    mul_le_mul (by exact_mod_cast hS) variance_narrow (variance_nonneg _) (by positivity)
  have b : lift ^ 2 * nonceProxy ≤ 0.78785 ^ 2 * nonceProxy :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lift_mem.1 lift_mem.2 2) (by norm_num [nonceProxy])
  have c : (0.78785 : ℝ) ^ 2 * nonceProxy ≤ 207665376 := by norm_num [nonceProxy]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a (b.trans c)) (sq_nonneg l)]
theorem side' (hS : #S ≤ n) (hs : s ∈ testedKey.support) (i) {l : ℝ} (small : |l| ≤ 1 / 3000) :
    ∑ c ∈ ball 49, mean (unif Residues) (fun φ => mean (unif (Party → Use.Coins .narrowNoise)) fun u =>
      .ofReal (exp (l * narrowClear S (nonce (plainBlock φ) k) u c s t i))) ≤
    .ofReal (#(ball 49) * (1.00001 * exp (l ^ 2 * narrowProxy n / 2))) := by
  refine (sum_le_sum fun c hc => clear_mgf' k t hS hs hc i small).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← mul_sum]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (ball_mgf (B := 4100) _
    (fun m => by exact_mod_cast factor_le (rest_le hs t) i m) l) (by positivity)).trans (le_of_eq ?_))
  rw [mul_left_comm, mul_assoc 1.00001, ← exp_add, narrowProxy]
  congr 3; ring
/-- Markov's step for both signs and all coordinates, at the slope l. -/
theorem ind_le' {m : ℕ} (v : Fin m → ℝ) {l : ℝ} (hl : 0 ≤ l) : ind (∃ i, narrowRoom < |v i|) ≤ .ofReal (exp (-(l * 227900))) *
    ∑ i, (ENNReal.ofReal (exp (l * v i)) + .ofReal (exp (-l * v i))) := by
  by_cases h : ∃ i, narrowRoom < |v i|
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (mul_le_mul' le_rfl (single_le_sum (f := fun i => ENNReal.ofReal (exp (l * v i)) +
      .ofReal (exp (-l * v i))) (fun _ _ => zero_le) (mem_univ i)))
    have one {x : ℝ} (hx : l * 227900 ≤ x) : 1 ≤ ENNReal.ofReal (exp (-(l * 227900))) * .ofReal (exp x) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal, one_le_exp_iff]; linarith
    refine le_trans (show _ ≤ (1 : ℝ≥0∞) by unfold ind; split_ifs <;> simp) ?_
    rw [narrowRoom, lt_abs] at hi
    rcases hi with hi | hi
    · exact (one (by nlinarith)).trans (mul_le_mul' le_rfl le_self_add)
    · exact (one (by nlinarith)).trans (mul_le_mul' le_rfl le_add_self)
  · simp [ind, h]
/-- The chance that the second part leaves its room, for the challenge c. -/
def leaves (S : Finset Party) (k : Fin 7) (s : Pair) (t : Vec 6 Fq) (c : Challenge) : ℝ≥0∞ :=
  mean (unif Residues) fun φ => mean (unif (Party → Use.Coins .narrowNoise)) fun u =>
    ind (∃ i, narrowRoom < |narrowClear S (nonce (plainBlock φ) k) u c s t i|)
/-- Its mean over one value of SampleInBall. -/
theorem leaves_ball (hS : #S ≤ n) (hs : s ∈ testedKey.support) :
    .ofReal (1.001 / #(ball 49)) * ∑ c ∈ ball 49, leaves S k s t c ≤ .ofReal (narrowOne n) := by
  have V := proxy_pos n
  set l := 227900 / narrowProxy n with hl
  have l0 : 0 ≤ l := by positivity
  have small : |l| ≤ 1 / 3000 := by
    rw [abs_of_nonneg l0, hl, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have total : ∑ c ∈ ball 49, leaves S k s t c ≤ .ofReal (exp (-(l * 227900))) *
      (1536 * (2 * .ofReal (#(ball 49) * (1.00001 * exp (l ^ 2 * narrowProxy n / 2))))) := by
    refine (sum_le_sum fun c _ => mean_mono _ fun φ _ => mean_mono _ fun u _ => ind_le' _ l0).trans ?_
    simp only [mean_mul, mean_sum, mean_add]
    rw [← mul_sum, sum_comm]
    refine mul_le_mul' le_rfl ((sum_le_card_nsmul _ _ (2 * ENNReal.ofReal (#(ball 49) * (1.00001 * exp (l ^ 2 * narrowProxy n / 2))))
      fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]; norm_num))
    rw [sum_add_distrib, two_mul]
    exact add_le_add (side' k t hS hs i small) ((side' k t hS hs i (l := -l) (by rwa [abs_neg])).trans_eq (by rw [neg_sq]))
  refine (mul_le_mul' le_rfl total).trans ?_
  have pos := ball_pos
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 1536, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : exp (-(l * 227900)) * exp (l ^ 2 * narrowProxy n / 2) = exp (-(227900 ^ 2 / (2 * narrowProxy n))) := by
    rw [← exp_add, hl]; congr 1; field_simp; ring
  have x := exp_pos (-(227900 ^ 2 / (2 * narrowProxy n)))
  calc _ = 1.001 * 1536 * 2 * 1.00001 * (exp (-(l * 227900)) * exp (l ^ 2 * narrowProxy n / 2)) := by field_simp
    _ ≤ _ := by rw [e, narrowOne]; nlinarith
theorem narrowOne_nonneg (n : ℕ) : 0 ≤ narrowOne n := by rw [narrowOne]; positivity
/-- For up to n signers the second part leaves its room with chance at most 16 narrowOne n. -/
theorem narrowTail_by (n : ℕ) : NarrowTail n (16 * narrowOne n) := fun S k s A hS hs => by
  have p := narrowOne_nonneg n
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Wit.outer_eq]
  simp only [Wit.prob, mean_bind', mean_pure']
  rw [mean_comm]
  refine le_trans (mean_mono _ fun o _ => ?_) ((mean_draw (leaves S k s (_root_.Common.image A s))).trans
    ((mul_le_mul' le_rfl (leaves_ball k _ hS hs)).trans ?_))
  · cases o with
    | none => simp [ind]
    | some jc => simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.elim_some]; exact le_rfl
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ## Rank 0 -/
/-- The tail of the second part when the first of the 16 challenges is good. -/
def NarrowTail0 (n : ℕ) (δ : ℝ) : Prop := ∀ (S : Finset Party) (k : Fin 7) s A, #S ≤ n → s ∈ testedKey.support →
  Ideal.chance (do let φ ← unif Residues; let c ← challengeDraw; let u ← unif (Party → Use.Coins .narrowNoise); pure (φ, c, u))
    (fun x => ∃ jc ∈ x.2.1, jc.1 = 0 ∧
      ∃ i, narrowRoom < |narrowClear S (nonce (plainBlock x.1) k) x.2.2 jc.2 s (_root_.Common.image A s) i|) ≤ δ
theorem mean_draw0 (g : Challenge → ℝ≥0∞) : mean challengeDraw (fun o => o.elim 0 fun jc => ind (jc.1 = 0) * g jc.2) ≤
    .ofReal (1.001 / #(ball 49)) * ∑ c ∈ ball 49, g c := by
  rw [challengeDraw, mean_map]
  calc _ ≤ mean (each 16 fun _ => (unif Out).map sampleInBall) fun c => ind (c 0 ∈ ball 49) * g (c 0) := by
        refine mean_mono _ fun c _ => ?_
        cases e : firstGood c with
        | none => exact zero_le
        | some j =>
          have good : GoodChallenge (c j) := by simpa using List.find?_some e
          by_cases j0 : j = 0
          · subst j0; simp [ind, good_mem good]
          · simp [ind, j0]
    _ = mean ((unif Out).map sampleInBall) fun c => ind (c ∈ ball 49) * g c :=
        mean_at _ 0 fun c => ind (c ∈ ball 49) * g c
    _ ≤ _ := mean_ball g
theorem narrowTail0 (n : ℕ) : NarrowTail0 n (narrowOne n) := fun S k s A hS hs => by
  refine ENNReal.toReal_le_of_le_ofReal (narrowOne_nonneg n) ?_
  rw [Wit.outer_eq]
  simp only [Wit.prob, mean_bind', mean_pure']
  rw [mean_comm]
  refine le_trans (mean_mono _ fun o _ => ?_) ((mean_draw0 (leaves S k s (_root_.Common.image A s))).trans (leaves_ball k _ hS hs))
  cases o with
  | none => simp [ind]
  | some jc =>
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.elim_some]
    by_cases j0 : jc.1 = 0
    · simp only [j0, true_and]; rw [show ind True = 1 from if_pos trivial, one_mul]; exact le_rfl
    · simp [j0, ind]
end Graupel.Luck.Tail
