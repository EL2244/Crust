import ExactSeeds.Proof.GuessRate
import ExactSeeds.Proof.GuessLaw
import ExactSeeds.Proof.Wide
import ExactSeeds.Proof.Delta
/-! # Witnesses for the distribution of a release

Under the key 0 a stock pass signs with a chance near 0.195 at a regular matrix. So the bound on the distribution has content
there, and it fails without its term for an overflow. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical ExactSeeds.Online ExactSeeds.Proof ExactSeeds.Proof.Guess
open Common.Regularity hiding size_le_iff size_lt_iff
open Common hiding law
open Finset hiding image
open LowerBounds.Exact hiding simulate attempt
open scoped BigOperators ENNReal
namespace OnGuess
end OnGuess
open OnGuess
variable (H : Bytes → Out)

set_option exponentiation.threshold 2000 in
theorem OnGuess.numbers_ge : (0.1953 : ℝ) ≤ ((1048183 : ℝ) / 1048576) ^ 1280 * ((8374128 : ℝ) / 8380417) ^ 1536 := by norm_num

theorem OnGuess.low_zero : low (0 : Vec 6 Fq) = 0 := funext fun _ => by simp [low_form, modpm]

/-- At `t = 0` no place hints, so a simulated view passes if both norm tests pass. -/
theorem OnGuess.simulate_often (mu : Bytes) :
    0.1953 ≤ chanceOf (LowerBounds.Exact.simulate (fixedHash H) 0 mu) (fun v => Passes v.2.2) := by
  have hD : ∀ v : View, 0 ≤ (if Passes v.2.2 then (1 : ℝ) else 0) ∧ (if Passes v.2.2 then (1 : ℝ) else 0) ≤ 1 :=
    fun v => by split_ifs <;> norm_num
  have e0 : chanceOf (LowerBounds.Exact.simulate (fixedHash H) 0 mu) (fun v => Passes v.2.2) =
      E (law (LowerBounds.Exact.simulate (fixedHash H) 0 mu)) fun v => if Passes v.2.2 then 1 else 0 := by
    rw [chanceOf, ← E_Pr']; simp only [Pr'_pure_decide]
  rw [e0, law_simulate, boxInt, PMF.monad_map_eq_map, PMF.bind_map, E_bind_unif _ _ hD]
  simp only [Function.comp, E_map_unif, modq_box]
  rw [expect_pi (φ := nonceAt) nonceAt_injective mem_span_nonce
    (fun y => 𝔼 u, if Passes (out H mu (flatMarks H 0 mu y u)).2.2 then (1 : ℝ) else 0)]
  let gz : Fq → ℝ := fun x => if zMark 0 x = true then 1 else 0
  let gu : Fq → ℝ := fun w => if |lo w| < 261888 - 196 then 1 else 0
  have point : ∀ y u, (∏ i, gz (y i)) * ∏ k, gu (u k) ≤
      (if Passes (out H mu (flatMarks H 0 mu y u)).2.2 then (1 : ℝ) else 0) := by
    intro y u
    simp only [gz, gu, prod_boole, mem_univ, forall_true_left]
    by_cases c : (∀ i, zMark 0 (y i) = true) ∧ ∀ k, |lo (u k)| < 261888 - 196
    · have m (k) : (out H mu (flatMarks H 0 mu y u)).2.2.2 k = some false := by
        simp only [out, flatMarks, view, lowMark, sub_zero, if_pos (c.2 k), low_zero, modq_zero, scale_zero, hint,
          Pi.zero_apply, neg_zero, add_zero, ne_eq, not_true, decide_false]
      rw [if_pos c.1, if_pos c.2, if_pos ⟨c.1, fun k => by rw [m]; simp, by simp [weight, LowerBounds.Exact.hintsOf, m]⟩, one_mul]
    · refine le_trans (le_of_eq ?_) (hD _).1
      split_ifs with a b
      · exact absurd ⟨a, b⟩ c
      all_goals simp
  calc _ ≤ ((1048183 : ℝ) / 1048576) ^ 1280 * ((8374128 : ℝ) / 8380417) ^ 1536 := numbers_ge
    _ = (𝔼 x ∈ span (-524287) 1048576, gz x) ^ (5 * 256) * (𝔼 w : Fq, gu w) ^ (6 * 256) := by
        rw [show (𝔼 x ∈ span (-524287) 1048576, gz x) = 1048183 / 1048576 by
          simp only [gz]; rw [expect_ite, count_z, card_span _ (by norm_num [q])]; norm_num,
          show (𝔼 w : Fq, gu w) = 8374128 / 8380417 by
          simp only [gu]; rw [expect_ite, count_low, card_univ, ZMod.card]; norm_num [q]]
    _ = 𝔼 y ∈ Fintype.piFinset (fun _ : Fin (5 * 256) => span (-524287) 1048576), 𝔼 u : Vec 6 Fq,
        (∏ i, gz (y i)) * ∏ k, gu (u k) := by
        simp only [← mul_expect, ← expect_mul, expect_prod_piFinset, expect_prod_pi]
    _ ≤ _ := expect_le_expect fun y _ => expect_le_expect fun u _ => point y u

theorem OnGuess.short_zero : size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4 := by simp [size]

theorem OnGuess.stock_eq (A : Mat) (s : Pair) (mu : Bytes) :
    Stock.attempt (fixedHash H) 55 A s mu = sigOn H A s mu <$> sample (nonce 5) := by
  rw [← stockAttempt, prog_map_eq, attempt_bind]
  rfl
theorem OnGuess.refuse_eq (A : Mat) (s : Pair) (mu : Bytes) : pr (sigOn H A s mu <$> sample (nonce 5)) none =
    1 - chanceOf (LowerBounds.Exact.attempt (fixedHash H) A s mu) fun r => Passes r.1.2.2 := by
  have hchance : chanceOf (LowerBounds.Exact.attempt (fixedHash H) A s mu) (fun r => Passes r.1.2.2) =
      chanceOf (sample (nonce 5)) fun b => Passes (keyedOut H A s mu (modq b)).1.2.2 := by
    simp only [chanceOf, attempt_bind]
  rw [hchance, ← chanceOf_not]
  refine pr_none fun b => ?_
  simp only [sigOn, keyedOut]
  split_ifs with h <;> simp [h]
theorem OnGuess.sign_chance (A : Mat) (s : Pair) (mu : Bytes) :
    ((law (Stock.attempt (fixedHash H) 55 A s mu)).toOuterMeasure {x | x ≠ none}).toReal =
      chanceOf (LowerBounds.Exact.attempt (fixedHash H) A s mu) fun r => Passes r.1.2.2 := by
  have := toReal_event_compl (law (Stock.attempt (fixedHash H) 55 A s mu)) {none}
  rw [PMF.toOuterMeasure_apply_singleton, stock_eq] at this
  rw [stock_eq]
  refine this.trans ?_
  change 1 - pr _ _ = _
  rw [refuse_eq, sub_sub_cancel]
theorem OnGuess.attempt_often (A : Mat) (mu : Bytes) :
    0.1953 - fine A / 2 ≤ chanceOf (LowerBounds.Exact.attempt (fixedHash H) A 0 mu) fun r => Passes r.1.2.2 := by
  have gap := one_test H (A := A) (mu := mu) short_zero.1 short_zero.2
    fun v => pure (@decide (¬ Passes v.2.2) (propDecidable _))
  change chanceOf _ (fun r : Shown => ¬ Passes r.1.2.2) ≤ chanceOf _ (fun v : View => ¬ Passes v.2.2) + _ at gap
  rw [chanceOf_not, chanceOf_not, image_zero] at gap
  linarith [simulate_often H mu]

/-- Witness: the key 0 is short, and under it a stock pass signs with a chance of at least 0.1953 less half the irregularity of
the matrix, for every hash. -/
theorem pass_often (A : Mat) (mu : Bytes) : (size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4) ∧
    0.1953 - fine A / 2 ≤ ((law (Stock.attempt (fixedHash H) 55 A 0 mu)).toOuterMeasure {x | x ≠ none}).toReal :=
  ⟨short_zero, sign_chance H A 0 mu ▸ attempt_often H A mu⟩

set_option exponentiation.threshold 400 in
/-- Some matrix has both of its terms small. -/
theorem OnGuess.exists_both {B : ℕ} (hB : B ≤ 13 * 1023) : ∃ A : Mat, fine A + wide B A ≤ 1 / 2 ^ 199 := by
  refine exists_le_of_expect_le univ_nonempty ?_ |>.imp fun _ h => h.2
  rw [expect_add_distrib]
  refine (add_le_add Common.Regularity.Main.meanFine.2 (meanWide B hB)).trans ?_
  have : (1 : ℝ) / 2 ^ 395 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have e : (1 : ℝ) / 2 ^ 199 = 1 / 2 ^ 200 + 1 / 2 ^ 200 := by norm_num
  linarith

/-- The release of an attempt with no lie, on a nonce of its own. -/
def OnGuess.release (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ) : PMF (Option Sig) := law (do
  let y ← sample (nonce 5); let m ← sample (unif Gate)
  honest (fixedHash H) S.σ S.B A s mu y fun k => (m k).val + named k)

/-- Witness: at the design's slots there is a matrix at which releases under the key 0 lie within `2^-70` of stock signatures,
for every hash and message. -/
theorem release_close (f : ℕ) (hf : f ≤ 12) (carry : Bool) :
    ∃ A : Mat, ∀ H mu, statDist (given (release H ⟨design, f, carry⟩ A 0 mu 0) (· ≠ none))
      (given (law (Stock.attempt (fixedHash H) 55 A 0 mu)) (· ≠ none)) ≤ 1 / 2 ^ 70 := by
  obtain ⟨A, hA⟩ := exists_both (B := (f + 1) * 1023) (by omega)
  refine ⟨A, fun H mu => ?_⟩
  have h := distribution H ⟨design, f, carry⟩ A 0 mu 0 short_zero.1 short_zero.2 fun _ => ⟨le_rfl, by positivity⟩
  have p := (pass_often H A mu).2
  have f0 := Common.Regularity.Main.meanFine.1 A
  have w0 := wide_nonneg ((f + 1) * 1023) A
  have d := designDelta.2
  change _ * statDist (given (release H ⟨design, f, carry⟩ A 0 mu 0) _) _ ≤ 0.195356 * design.delta + wide ((f + 1) * 1023) A at h
  have s0 := statDist_nonneg (given (release H ⟨design, f, carry⟩ A 0 mu 0) (· ≠ none))
    (given (law (Stock.attempt (fixedHash H) 55 A 0 mu)) (· ≠ none))
  have small : (1 : ℝ) / 2 ^ 199 ≤ 0.01 / 2 ^ 70 := by norm_num
  have tiny : (0.01 : ℝ) / 2 ^ 70 ≤ 0.01 := by norm_num
  have := mul_le_mul_of_nonneg_right (le_trans (show (0.19 : ℝ) ≤ 0.1953 - fine A / 2 by linarith) p) s0
  linarith

/-- The sorting that always overflows. -/
def OnGuess.jammed (n : ℕ) : Sorting n := ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩

theorem OnGuess.release_jammed (f : ℕ) (A : Mat) (s : Pair) (mu : Bytes) :
    release H ⟨⟨jammed 6, jammed 3, jammed 2⟩, f, false⟩ A s mu 0 = PMF.pure none := by
  rw [release, law_sample_bind, ← PMF.bind_const (nonce 5) (PMF.pure none)]
  refine congrArg _ (funext fun y => ?_)
  rw [law_sample_bind, ← PMF.bind_const (unif Gate) (PMF.pure none)]
  refine congrArg _ (funext fun m => ?_)
  exact (congrArg law (congrArg Prog.ret (if_neg fun c => c.1.1 trivial))).trans (law_ret _)

/-- Control: the bound on the distribution fails without its term for an overflow, since a sorting that always overflows
releases nothing. -/
theorem needs_delta : ∃ (S : Setting) (A : Mat), ∀ H mu,
    wide S.B A < ((law (Stock.attempt (fixedHash H) 55 A 0 mu)).toOuterMeasure {x | x ≠ none}).toReal *
      statDist (given (release H S A 0 mu 0) (· ≠ none)) (given (law (Stock.attempt (fixedHash H) 55 A 0 mu)) (· ≠ none)) := by
  obtain ⟨A, hA⟩ := exists_both (B := (1 + 1) * 1023) (by omega)
  refine ⟨⟨⟨jammed 6, jammed 3, jammed 2⟩, 1, false⟩, A, fun H mu => ?_⟩
  have p := (pass_often H A mu).2
  have f0 := Common.Regularity.Main.meanFine.1 A
  have w0 := wide_nonneg ((1 + 1) * 1023) A
  have small : (1 : ℝ) / 2 ^ 199 ≤ 0.01 := by norm_num
  generalize law (Stock.attempt (fixedHash H) 55 A 0 mu) = r at *
  have z : r.toOuterMeasure {x | x ≠ none} ≠ 0 := fun e => by rw [e, ENNReal.toReal_zero] at p; linarith
  have d := abs_apply_sub_le (given (PMF.pure none) (· ≠ none)) (given r (· ≠ none)) none
  rw [given_of_null (p := PMF.pure none) (by simp), given_apply z] at d
  simp only [PMF.pure_apply, ne_eq, not_true, if_true, if_false, zero_mul, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero,
    abs_one] at d
  rw [release_jammed, given_of_null (p := PMF.pure none) (by simp)]
  change wide ((1 + 1) * 1023) A < _
  have := mul_le_mul_of_nonneg_left d (ENNReal.toReal_nonneg (a := r.toOuterMeasure {x | x ≠ none}))
  linarith

/-! ## A guess is won if released pairs count -/

/-- The driver that runs one attempt with no lie to its release, and outputs what it gets. -/
def OnGuess.taker (msg : Bytes) : Driver (Bytes × Sig) :=
  .ask (.inr (.attempt none)) fun _ => .ask (.inr (.top 0 msg)) fun _ => .ask (.inr (.low 0 none)) fun _ =>
    .ask (.inr (.nonce 0 none)) fun _ => .ask (.inr (.window 0 0)) fun _ => .ask (.inr (.release 0)) fun r =>
      .ret (msg, (Option.bind r id).getD ⟨[], 0, fun _ => false⟩)
/-- The driver outputs an answer of the stock signer, released or not. -/
def OnGuess.Held (r : (Bytes × Sig) × State Plan) : Prop := ∃ x ∈ r.2.attempts, x.hidden.sig = some r.1.2 ∧ x.msg = r.1.1

theorem OnGuess.mean_serve_ask {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Plain (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ)
    (φ : α × σ → ℝ≥0∞) :
    mean (law ((Prog.ask x k).serve h s)) φ = mean (law (h x s)) fun r => mean (law ((k r.1).serve h r.2)) φ :=
  mean_law_bind (h x s) (fun r => (k r.1).serve h r.2) φ

theorem OnGuess.rate_ge (L : ℕ) (A : Mat) (mu : Bytes) :
    .ofReal (0.19 - fine A / 2) ≤ rate H L A 0 mu * mean (nonce 5) fun y => ind (sigOn H A 0 mu y ≠ none) := by
  let p := chanceOf (LowerBounds.Exact.attempt (fixedHash H) A 0 mu) fun r => Passes r.1.2.2
  let av := chanceOf (LowerBounds.Exact.simulate (fixedHash H) (image A 0) mu) fun v => Passes v.2.2
  have ex : (mean (nonce 5) fun y => ind (sigOn H A 0 mu y ≠ none)).toReal = p := by
    refine Eq.trans ?_ (sign_chance H A 0 mu)
    rw [stock_eq, law_map, law_sample, ← mean_ind, mean_map]
  have ep : pr (sigOn H A 0 mu <$> sample (nonce 5)) none = 1 - p := refuse_eq H A 0 mu
  obtain ⟨τ, τ0, τ1, hc⟩ := draw_law (L := L) (run := allFail (fixedHash H) (image A 0) mu) (allFail_true H _ mu) 300
  have a0 : 0.1953 ≤ av := by simp only [av, image_zero]; exact simulate_often H mu
  have p0 : 0.1953 - fine A / 2 ≤ p := attempt_often H A mu
  have a1 : av ≤ 1 := (Pr'_range _).2
  have p1 : 0 ≤ p ∧ p ≤ 1 := Pr'_range _
  have pos : 0 < ∑ i ∈ range (L + 1), (1 - av) ^ i :=
    sum_pos' (fun i _ => pow_nonneg (by linarith) _) ⟨0, mem_range.2 L.succ_pos, by simp⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * ∑ i ∈ range (L + 1), (1 - av) ^ i = ∑ i ∈ range (L + 1), (1 - p) ^ i :=
    ⟨_, div_mul_cancel₀ _ pos.ne'⟩
  have rt : rate H L A 0 mu ≠ ⊤ := ne_top_of_le_ne_top (by simp) (rate_le H L A 0 mu)
  have er : (rate H L A 0 mu).toReal = (1 - τ) * ρ := by
    rw [rate, ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)]
    simp only [ENNReal.toReal_pow]
    change pr (firstSome (roundOf (allFail (fixedHash H) (image A 0) mu) L) 300) (some true) *
      ∑ j ∈ range (L + 1), pr (sigOn H A 0 mu <$> sample (nonce 5)) none ^ j = _
    rw [ep, ← hρ, ← hc]; ring
  rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top rt (mean_ind_ne_top _ _)), ENNReal.toReal_mul, er, ex]
  refine ENNReal.ofReal_le_ofReal ?_
  have small : τ ≤ 0.005 := τ1.trans ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two (show 8 ≤ 300 by norm_num))).trans (by norm_num))
  have f0 := Common.Regularity.Main.meanFine.1 A
  rcases between p1.1 p1.2 (by linarith) a1 L hρ with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h.1 p1.1, mul_le_mul_of_nonneg_left (h.2.trans a1) τ0]
  · nlinarith [mul_le_mul_of_nonneg_right h.1 p1.1, mul_le_mul_of_nonneg_left (show ρ * p ≤ 1 by nlinarith) τ0]

/-- Control for the guess: if released pairs counted, a driver that starts one attempt would output an answer of the stock
signer under the key 0 with a chance of at least 0.19 less half the irregularity of the matrix. -/
theorem released_wins (S : Setting) (L : ℕ) (a : Rho × Mat) (msg : Bytes) : (taker msg).Starts 1 ∧
    .ofReal (0.19 - fine a.2 / 2) ≤ (run S (signed H S L a 0) (taker msg)).toOuterMeasure {r | Held r} := by
  refine ⟨by simp [Driver.Starts, taker, Prog.Calls, Ask.isAttempt], ?_⟩
  have h := mean_planLaw H S L a 0 msg (φ := fun p => ind (p.sig ≠ none ∧ p.low = none ∧ p.nonce = none))
    fun p e => ind_neg fun c => c.1 e
  have e (o : Option Sig) : (o.elim 0 fun σ => ind ((planOf H a.2 (image a.2 0) σ).sig ≠ none ∧
      (planOf H a.2 (image a.2 0) σ).low = none ∧ (planOf H a.2 (image a.2 0) σ).nonce = none)) = ind (o ≠ none) := by
    cases o <;> simp [planOf]
  simp only [e] at h
  refine ((rate_ge H L a.2 _).trans h.ge).trans ?_
  rw [← mean_ind, planLaw, mean_map, run, signed]
  generalize Stock.sign (fixedHash H) 55 (L + 1) a 0 = signer
  have put (r r' : Rec Plan) (l more : Online.Log) : (⟨[r], l⟩ : State Plan).put 0 r' more = ⟨[r'], more ++ l⟩ := rfl
  simp only [taker, mean_serve_ask, host, List.nil_append, List.getElem?_cons_zero, put, mean_law_bind, mean_law_pure]
  generalize image a.2 0 = t
  have mk : (simulated (fixedHash H) S L a t signer).make ([] : List (Rec Plan)).length none = pure .blank := rfl
  have lw (p : Plan) : (simulated (fixedHash H) S L a t signer).low p none = pure p.low := by
    simp only [simulated, if_true]
  have nn (p : Plan) : (simulated (fixedHash H) S L a t signer).nonce p true none = pure p.nonce := by
    simp only [simulated, and_self, if_true]
  have rl (p : Plan) : (simulated (fixedHash H) S L a t signer).release p = p.sig := rfl
  have ok : ∀ k : Fin (6 * 256), 0 ≤ (0 : Vec 6 ℤ) k ∧ (0 : Vec 6 ℤ) k ≤ S.f * 1023 := fun _ => ⟨le_rfl, by positivity⟩
  rw [mk, mean_law_pure]
  refine mean_mono _ fun r _ => ?_
  by_cases c : r.2.sig ≠ none ∧ r.2.low = none ∧ r.2.nonce = none
  · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 c.1
    simp only [lw, mean_law_pure, c.2.1, Option.isNone_none, nn, c.2.2, if_pos ok, mean_law_bind, List.getElem?_cons_zero, put,
      rl, hσ, Prog.serve, law_ret, mean_pure]
    exact (ind_le_one _).trans (le_mean _ fun _ _ => (ind_pos ⟨_, List.mem_singleton.2 rfl, hσ, rfl⟩).ge)
  · exact (ind_neg c).le.trans zero_le
end ExactSeeds.Witness
