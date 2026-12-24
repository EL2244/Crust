import Common.LowBits.Proof.FreshWorld
import Common.LowBits.Proof.FreshCells
import Common.LowBits.Proof.SignsPlan
import Common.LowBits.Proof.Game
/-! # One attempt under a random oracle that has fixed few answers -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal
variable {W : World} {μ : PMF (Rho × Mat)} {T : Settles W μ} {Q : Type} {R : Q → Type}

/-- The signer's tests on the nonce `y` and the challenge `c`. -/
def Tests (A : Mat) (s : Pair) (y : Vec 5 Fq) (c : Fin 256 → ℤ) : Prop :=
  size (centred (y + scale c (modq s.1))) < 524288 - 196 ∧ size (lowBits (A.app y - scale c (modq s.2))) < 261888 - 196 ∧
    size (centred (scale c (modq (low (image A s))))) < 261888 ∧
    weight (makeHint (-scale c (modq (low (image A s)))) (A.app y - scale c (modq s.2) + scale c (modq (low (image A s))))) ≤ 55
def result (A : Mat) (s : Pair) (y : Vec 5 Fq) (ct : Bytes) (c : Fin 256 → ℤ) : Option Sig :=
  if Tests A s y c then some ⟨ct, y + scale c (modq s.1),
    makeHint (-scale c (modq (low (image A s)))) (A.app y - scale c (modq s.2) + scale c (modq (low (image A s))))⟩ else none
theorem attempt_eq (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (mu : Bytes) :
    Stock.attempt hash 55 A s mu = sample (boxInt 5 (-524287) 1048575) >>= fun y =>
      hash (mu ++ w1Encode (highBits (A.app (modq y)))) >>= fun o => hash (take 48 o) >>= fun o' =>
        pure (result A s (modq y) (take 48 o) (sampleInBall o')) := by
  simp only [Stock.attempt, challengeOf, bind_assoc, pure_bind]
  refine congrArg _ (funext fun y => congrArg _ (funext fun o => congrArg _ (funext fun o' => congrArg _ ?_)))
  unfold result
  by_cases h : Tests A s (modq y) (sampleInBall o')
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h
theorem result_none {A : Mat} {s : Pair} {y : Vec 5 Fq} {ct : Bytes} {c : Fin 256 → ℤ} :
    result A s y ct c = none ↔ ¬ Tests A s y c := by
  unfold result; split_ifs with h <;> simp [h]
theorem result_ct {A : Mat} {s : Pair} {y : Vec 5 Fq} {ct : Bytes} {c : Fin 256 → ℤ} {σ : Sig}
    (h : result A s y ct c = some σ) : σ.ct = ct := by
  unfold result at h
  split_ifs at h
  rw [← Option.some.inj h]

theorem mean_attempt (A : Mat) (k : Pair) (mu : Bytes) (s : W.env.σ) (F : Option Sig × W.env.σ → ℝ≥0∞) :
    mean (lawWith W.env.answer (Stock.attempt W.hash 55 A k mu) s) F =
      mean (boxInt 5 (-524287) 1048575) fun y =>
        mean (lawWith W.env.answer (W.hash (mu ++ w1Encode (highBits (A.app (modq y))))) s) fun r =>
          mean (lawWith W.env.answer (W.hash (take 48 r.1)) r.2) fun r' =>
            F (result A k (modq y) (take 48 r.1) (sampleInBall r'.1), r'.2) := by
  rw [attempt_eq]
  refine (mean_bind ..).trans (congrArg _ (funext fun y => ?_))
  show mean (lawWith W.env.answer (W.hash _ >>= _) s) F = _
  rw [lawWith_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_bind, mean_bind]
  exact congrArg _ (funext fun r' => mean_pure ..)

theorem mean_oneIf {α : Type} (p : PMF α) (E : α → Prop) : mean p (fun a => oneIf (E a)) = .ofReal (chance p E) := by
  rw [ofReal_chance, outer_eq]

theorem energy_nonneg (v : Vec 6 ℤ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
attribute [local irreducible] energy Tests result sampleInBall

/-- The chance of a refusal, over a uniform answer that gives the challenge. -/
theorem refusal_le (moment : BallMoment) (fixedC : FixedChallenge) {A : Mat} {k : Pair} (hk : ShortKey k)
    (light : Light (low (image A k))) (hA : fine A ≤ 1 / 2 ^ 190) :
    mean (boxInt 5 (-524287) 1048575) (fun y => mean (unif Out) fun o => oneIf (¬ Tests A k (modq y) (sampleInBall o))) ≤
      .ofReal 0.998995 := by
  have law (o : Out) : chance (boxInt 5 (-524287) 1048575) (fun y => ¬ Tests A k (modq y) (sampleInBall o)) =
      1 - chance (attemptLaw (fun _ => o) A k []) (· ≠ none) := by
    rw [← chance_not, attemptLaw, run, attempt_eq, fixed_bind, fixed_sample]
    simp only [still, pure_bind, fixed_pure]
    refine Eq.trans ?_ (chance_map _ (fun y => result A k (modq y) (take 48 o) (sampleInBall o)) _).symm
    exact chance_congr fun y _ => by rw [not_not, result_none]
  rw [mean_comm]
  simp only [mean_oneIf]
  rw [mean_unif_ofReal fun o => chance_nonneg _ _]
  refine ENNReal.ofReal_le_ofReal ?_
  have point (o : Out) : chance (boxInt 5 (-524287) 1048575) (fun y => ¬ Tests A k (modq y) (sampleInBall o)) ≤
      (1 - 0.009389) + 0.009389 / 735400000000 * (energy (scale (sampleInBall o) (low (image A k))) : ℝ) := by
    have e0 := energy_nonneg (scale (sampleInBall o) (low (image A k)))
    have fc := fixedC A k [] o hk
    have l := law o
    have one := chance_le_one (boxInt 5 (-524287) 1048575) fun y => ¬ Tests A k (modq y) (sampleInBall o)
    generalize energy (scale (sampleInBall o) (low (image A k))) = e at e0 fc ⊢
    generalize chance (attemptLaw (fun _ => o) A k []) (· ≠ none) = x at fc l
    generalize chance (boxInt 5 (-524287) 1048575) (fun y => ¬ Tests A k (modq y) (sampleInBall o)) = x' at l one ⊢
    have e1 : (0 : ℝ) ≤ e := by exact_mod_cast e0
    by_cases c : e ≤ 735400000000
    · have := fc c
      have small : (1 / 2 ^ 190 : ℝ) ≤ 0.000001 := by norm_num
      linarith
    · have : (735400000000 : ℝ) ≤ e := by exact_mod_cast (not_le.1 c).le
      linarith
  refine (expect_le_expect fun o _ => point o).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect]
  have m := moment (low (image A k))
  have l : (energy (low (image A k)) : ℝ) ≤ 13400000000 := by exact_mod_cast light
  linarith

theorem hit_le {A : Mat} (hA : fine A ≤ 1 / 2 ^ 190) (mu : Bytes) {n : ℕ} (hn : n ≤ 2 ^ 80) (D : Finset Bytes) (hD : #D ≤ n) :
    mean (boxInt 5 (-524287) 1048575) (fun y => oneIf (mu ++ w1Encode (highBits (A.app (modq y))) ∈ D)) ≤
      .ofReal (1 / 2 ^ 190) := by
  rw [mean_oneIf]
  refine ENNReal.ofReal_le_ofReal ((commitment_hit A mu D).trans ?_)
  have : (#D : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hD.trans hn
  have : (#D : ℝ) / 2 ^ 400 ≤ 2 ^ 80 / 2 ^ 400 := by gcongr
  have : (2 ^ 80 / 2 ^ 400 : ℝ) ≤ 1 / 2 ^ 191 := by norm_num
  have : (1 / 2 ^ 190 : ℝ) / 2 = 1 / 2 ^ 191 := by norm_num
  have : (1 / 2 ^ 190 : ℝ) = 1 / 2 ^ 191 + 1 / 2 ^ 191 := by norm_num
  linarith
theorem seed_le {n : ℕ} (hn : n ≤ 2 ^ 80) : ((n + 1 : ℕ) / 2 ^ 384 : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 191) := by
  rw [show ((n + 1 : ℕ) / 2 ^ 384 : ℝ≥0∞) = .ofReal ((n + 1 : ℕ) / 2 ^ 384) by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ 81 := by exact_mod_cast (by omega : n + 1 ≤ 2 ^ 81)
  exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)

variable (Z : Lazy T) {A : Mat} (hA : fine A ≤ 1 / 2 ^ 190) {s : W.env.σ} {n : ℕ} (hs : Few T s n) (hn : n ≤ 2 ^ 80)
include Z hA hs hn
/-- An attempt is refused with chance at most 0.999. -/
theorem attempt_none (moment : BallMoment) (fixedC : FixedChallenge) {k : Pair} (hk : ShortKey k)
    (light : Light (low (image A k))) (mu : Bytes) :
    mean (lawWith W.env.answer (Stock.attempt W.hash 55 A k mu) s) (fun r => oneIf (r.1 = none)) ≤ .ofReal 0.999 := by
  rw [mean_attempt]
  refine (Z.two_calls hs _ _ (hit_le hA mu hn)
    (fun y o o' _ => oneIf (result A k (modq y) (take 48 o) (sampleInBall o') = none))
    (fun y o => oneIf (¬ Tests A k (modq y) (sampleInBall o)))
    (fun _ _ _ _ => oneIf_le_one _) fun _ _ _ _ _ => oneIf_mono result_none.1).trans ?_
  refine (add_le_add (add_le_add (refusal_le moment fixedC hk light hA) (seed_le hn)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- An attempt seldom signs with a zero challenge. -/
theorem attempt_zero (zero : BallZero) (k : Pair) (mu : Bytes) :
    mean (lawWith W.env.answer (Stock.attempt W.hash 55 A k mu) s) (fun r => r.1.elim 0 fun σ =>
      val W.env.answer (W.hash σ.ct) r.2 fun o => oneIf (sampleInBall o = 0)) ≤ .ofReal (1 / 2 ^ 189) := by
  rw [mean_attempt]
  refine (Z.two_calls hs _ _ (hit_le hA mu hn)
    (fun y o o' s' => (result A k (modq y) (take 48 o) (sampleInBall o')).elim 0 fun σ =>
      val W.env.answer (W.hash σ.ct) s' fun o => oneIf (sampleInBall o = 0)) (fun _ o => oneIf (sampleInBall o = 0))
    (fun y o o' s' => ?_) fun y o o' s' h => ?_).trans ?_
  · cases result A k (modq y) (take 48 o) (sampleInBall o') with
    | none => exact zero_le
    | some σ => rw [Option.elim_some]; exact val_le fun _ => oneIf_le_one _
  · cases e : result A k (modq y) (take 48 o) (sampleInBall o') with
    | none => exact zero_le
    | some σ =>
      rw [Option.elim_some, result_ct e, val, T.known _ _ _ h, mean_pure]
  · rw [mean_const, mean_oneIf]
    refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal zero) (seed_le hn)) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
end Common.LowBits
