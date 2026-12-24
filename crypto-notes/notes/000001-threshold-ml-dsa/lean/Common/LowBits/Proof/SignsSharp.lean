import Common.LowBits.Proof.FreshProbe
import Common.LowBits.Proof.Signs
import Common.LowBits.Proof.BallMoment
/-! # A sharper rate for the signer under a random oracle

The share of patterns with at most 55 hints is at least a Poisson share, and so at least a linear function of the odds of
a hint. These odds are at most a linear function of the energy of `c t₀`, whose mean over the challenge is known. So the
mean passes through both steps, and one pass is refused with chance at most 0.98. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Common.LowBits.Sharp
open Classical Finset Regularity
open scoped BigOperators ENNReal

theorem share {W : ℕ → ℝ} {O v : ℝ} (O0 : 0 < O) (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (num : v * Real.exp O ≤ ∑ m ∈ range 56, O ^ m / m.factorial)
    (step : ∀ m, ((m + 1 : ℕ) : ℝ) * W (m + 1) ≤ O * W m) (h55 : 0 ≤ W 55) (M : ℕ) :
    v * ∑ m ∈ range (56 + M), W m ≤ ∑ m ∈ range 56, W m := by
  set p : ℕ → ℝ := fun m => O ^ m / m.factorial with hp
  have p0 (m : ℕ) : 0 < p m := by positivity
  have anti : Antitone fun m => W m / p m := antitone_nat_of_succ_le fun m => by
    have e : p (m + 1) = O * p m / ((m + 1 : ℕ) : ℝ) := by
      simp only [hp, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    have m0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [e, div_div_eq_mul_div, div_le_div_iff₀ (mul_pos O0 (p0 m)) (p0 m)]
    nlinarith [mul_le_mul_of_nonneg_right (step m) (p0 m).le]
  set r := W 55 / p 55 with hr
  have r0 : 0 ≤ r := div_nonneg h55 (p0 _).le
  have low : r * ∑ m ∈ range 56, p m ≤ ∑ m ∈ range 56, W m := by
    rw [mul_sum]
    exact sum_le_sum fun m hm => (le_div_iff₀ (p0 m)).1 (anti (Nat.lt_succ_iff.1 (mem_range.1 hm)))
  have high : ∑ m ∈ range M, W (56 + m) ≤ r * ∑ m ∈ range M, p (56 + m) := by
    rw [mul_sum]
    exact sum_le_sum fun m _ => (div_le_iff₀ (p0 _)).1 (anti (by omega : 55 ≤ 56 + m))
  have all : ∑ m ∈ range 56, p m + ∑ m ∈ range M, p (56 + m) ≤ Real.exp O := by
    rw [← sum_range_add]
    exact Real.sum_le_exp_of_nonneg O0.le _
  rw [sum_range_add]
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left all v0).trans num) r0
  have b := mul_le_mul_of_nonneg_left high v0
  have c := mul_le_mul_of_nonneg_left low (sub_nonneg.2 v1)
  change r * (v * (∑ m ∈ range 56, p m + ∑ m ∈ range M, p (56 + m))) ≤ r * ∑ m ∈ range 56, p m at a
  nlinarith

/-- A line below the Poisson share of at most 55 events, checked at the whole numbers. -/
theorem line_le (k : ℕ) (lo : 30 ≤ k) (hi : k ≤ 70) :
    (1.531 - 0.0221 * (k - 1) : ℝ) * 2.7182818286 ^ k ≤ ∑ m ∈ range 56, (k : ℝ) ^ m / m.factorial := by
  interval_cases k <;> simp only [sum_range_succ, sum_range_zero, Nat.factorial] <;> norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Patterns with at most 55 hints hold a share of the weight that falls at most linearly with the odds. -/
theorem few_hints {n h : ι → ℝ} (n0 : ∀ k, 0 < n k) (h0 : ∀ k, 0 ≤ h k) {O : ℝ} (lo : 30 ≤ O) (odds : ∑ k, h k / n k ≤ O)
    (pos : 0 ≤ 1.531 - 0.0221 * O) :
    (1.531 - 0.0221 * O) * ∏ k, (n k + h k) ≤ ∑ b : ι → Bool with #{k | b k} ≤ 55, Poisson.weigh n h b := by
  have w0 (b : ι → Bool) : 0 ≤ Poisson.weigh n h b := prod_nonneg fun k _ => by split_ifs; exacts [h0 k, (n0 k).le]
  have l0 (m : ℕ) : 0 ≤ Poisson.level n h m := sum_nonneg fun b _ => w0 b
  have up : O ≤ ⌈O⌉₊ := Nat.le_ceil O
  have down : (⌈O⌉₊ : ℝ) < O + 1 := Nat.ceil_lt_add_one (by linarith)
  have k0 : 30 ≤ ⌈O⌉₊ := by exact_mod_cast lo.trans up
  have k1 : ⌈O⌉₊ ≤ 70 := Nat.ceil_le.2 (by push_cast; linarith)
  have e : Real.exp (⌈O⌉₊ : ℕ) ≤ 2.7182818286 ^ ⌈O⌉₊ := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
  have key := share (W := Poisson.level n h) (O := ⌈O⌉₊) (v := 1.531 - 0.0221 * O) (by linarith) pos (by linarith)
    (le_trans (mul_le_mul (by linarith) e (Real.exp_pos _).le (by linarith)) (line_le _ k0 k1))
    (fun m => Poisson.step n0 h0 (odds.trans up) m) (l0 55) (Fintype.card ι)
  have full (b : ι → Bool) : #{k | b k} < 56 + Fintype.card ι := by
    have : #{k | b k} ≤ Fintype.card ι := card_le_univ _
    omega
  have near (b : ι → Bool) : #{k | b k} < 56 ↔ #{k | b k} ≤ 55 := by omega
  rw [Poisson.sum_level, Poisson.sum_level] at key
  simp only [full, near, filter_true, Poisson.sum_weigh] at key
  exact key

theorem odds_le {n h d : ℝ} (sum : n + h = 523383) (h0 : 0 ≤ h) (few : h ≤ 200508) (hd : h ≤ |d|) :
    h / n ≤ 20700 / 2 / 523383 + d ^ 2 * (1 / (2 * 20700 * 523383) + 1 / (523383 * 322875)) := by
  have n0 : 322875 ≤ n := by linarith
  have sq : h ^ 2 ≤ d ^ 2 := by rw [← sq_abs d]; gcongr
  have e : h / n = h / 523383 + h ^ 2 / (523383 * n) := by
    rw [show (523383 : ℝ) = n + h from sum.symm]
    field_simp
  have a : h ^ 2 / (523383 * n) ≤ d ^ 2 / (523383 * 322875) := by gcongr
  have b : h ≤ 20700 / 2 + h ^ 2 / (2 * 20700) := by nlinarith [sq_nonneg (h - 20700)]
  rw [e]
  linarith

/-- The share of passing patterns that the energy `E` of `c t₀` leaves at least. -/
def left (E : ℝ) : ℝ := 1.531 - 0.0221 * (30.375 + 5.207e-11 * E)

theorem count_accepts (card : Fintype.card ι ≤ 1536) (a : ι → ZMod 16) {e : ι → Fq} {d : ι → ℤ}
    (he : ∀ k, Small (e k) 196) (hd : ∀ k, |d k| ≤ 200704) (pos : 0 ≤ left ((∑ k, d k ^ 2 : ℤ) : ℝ)) :
    left ((∑ k, d k ^ 2 : ℤ) : ℝ) * 523383 ^ Fintype.card ι ≤
      (#{w : ι → Fq | (fun k => hi (w k)) = a ∧ Accepts fun k => lowMark (e k) (d k) (w k)} : ℝ) := by
  obtain ⟨C, mem⟩ : ∃ C : ι → Finset Fq, ∀ k s, s ∈ C k ↔ hi s = a k :=
    ⟨fun k => univ.filter fun w => hi w = a k, fun k s => by rw [mem_filter, and_iff_right (mem_univ s)]⟩
  have he' (k) : Small (d k : Fq) 200704 := ⟨_, rfl, hd k⟩
  set T : ι → Bool → Finset Fq := fun k b => piece (C k) (lowMark (e k) (d k)) (some b) with hT
  have memT (k b s) : s ∈ T k b ↔ hi s = a k ∧ lowMark (e k) (d k) s = some b := by
    simp only [hT, mem_piece, mem]
  have sum (k) : (#(T k false) : ℝ) + #(T k true) = 523383 := by exact_mod_cast low_sum (mem k) (he k) (he' k)
  have few (k) : (#(T k true) : ℝ) ≤ 200508 := by exact_mod_cast hinted_le (mem k) (he k) (he' k)
  have near (k) : (#(T k true) : ℝ) ≤ |(d k : ℝ)| := by exact_mod_cast hinted_le_abs (mem k) (he k) (hd k)
  have s0 : (0 : ℝ) ≤ ((∑ k, d k ^ 2 : ℤ) : ℝ) := by exact_mod_cast sum_nonneg fun k _ => sq_nonneg (d k)
  have key := few_hints (n := fun k => (#(T k false) : ℝ)) (h := fun k => (#(T k true) : ℝ))
    (O := 30.375 + 5.207e-11 * ((∑ k, d k ^ 2 : ℤ) : ℝ))
    (fun k => by linarith [sum k, few k]) (fun k => Nat.cast_nonneg _) (by linarith) (by
      refine (sum_le_sum fun k _ => odds_le (sum k) (Nat.cast_nonneg _) (few k) (near k)).trans ?_
      rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
      have c : (Fintype.card ι : ℝ) ≤ 1536 := by exact_mod_cast card
      push_cast at s0 ⊢
      linarith) pos
  simp only [sum, prod_const, card_univ] at key
  have pick (k) (b : Bool) : (if b = true then (#(T k true) : ℝ) else #(T k false)) = #(T k b) := by cases b <;> rfl
  simp only [Poisson.weigh, pick] at key
  refine key.trans (le_count T (fun b => #{k | b k} ≤ 55) (fun k => ?_) fun w b hb hw => ?_)
  · exact disjoint_left.2 fun s h1 h2 => by
      have := ((memT _ _ _).1 h1).2.symm.trans ((memT _ _ _).1 h2).2
      simp at this
  · have at' (k) := (memT _ _ _).1 (hw k)
    refine mem_filter.2 ⟨mem_univ _, funext fun k => (at' k).1, fun k => by simp [(at' k).2], ?_⟩
    simpa only [fun k => (at' k).2, Option.some.injEq] using hb

theorem share_accepts (card : Fintype.card ι ≤ 1536) {e : ι → Fq} {d : ι → ℤ}
    (he : ∀ k, Small (e k) 196) (hd : ∀ k, |d k| ≤ 200704) (pos : 0 ≤ left ((∑ k, d k ^ 2 : ℤ) : ℝ)) :
    left ((∑ k, d k ^ 2 : ℤ) : ℝ) * (16 * 523383 / 8380417) ^ Fintype.card ι ≤
      𝔼 w : ι → Fq, ind (Accepts fun k => lowMark (e k) (d k) (w k)) := by
  have total : (#(univ : Finset (ι → Fq)) : ℝ) = 8380417 ^ Fintype.card ι := by
    rw [card_univ, Fintype.card_fun, ZMod.card]
    simp only [q, Nat.cast_pow, Nat.cast_ofNat]
  have cells : (Fintype.card (ι → ZMod 16) : ℝ) = 16 ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have cnt := fun a => count_accepts card a he hd pos
  generalize left ((∑ k, d k ^ 2 : ℤ) : ℝ) = v at cnt ⊢
  rw [expect_eq_sum_div_card, total, div_pow, ← mul_div_assoc, mul_pow, ← sum_fiberwise (s := univ) fun w k => hi (w k)]
  gcongr
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum univ _ (v * 523383 ^ Fintype.card ι) fun a _ => (cnt a).trans_eq ?_)
  · rw [card_univ, nsmul_eq_mul, cells]
    ring
  · simp only [ind, sum_boole, filter_filter]

theorem rates : (0.1953 : ℝ) ≤ (1048183 / 1048576) ^ (5 * 256) * (16 * 523383 / 8380417) ^ (6 * 256) := by norm_num

/-- An attempt whose challenge comes from `o` signs with a chance that falls at most linearly with the energy of `c t₀`. -/
theorem fixedChallenge (A : Mat) (s : Pair) (mu : Bytes) (o : Out) (hs : ShortKey s)
    (pos : 0 ≤ left (energy (scale (sampleInBall o) (low (image A s))))) :
    0.1953 * left (energy (scale (sampleInBall o) (low (image A s)))) - fine A / 2 ≤
      chance (attemptLaw (fun _ => o) A s mu) (· ≠ none) := by
  set H : Bytes → Out := fun _ => o with hH
  have ne : (span (-524287) 1048576).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have s1 (a k) : Small (e1 H s mu a k) 196 := small_key _ hs.1 k
  have s2 (a k) : Small (e2 H s mu a k) 196 := small_key _ hs.2 k
  have s0 (a k) : Small (e0 H A s mu a k) 200704 := small_low _ _ k
  have near := Main.pieces _ _ _ A _ hi (zMarks H s mu) (lowMarks H A s mu) psiY psiF
    (fun x => ind ((∀ k, x.2.1 k = true) ∧ Accepts x.2.2)) ne
    (fun a k => z_envelope Main.envY (s1 a k)) (fun a k => low_envelope Main.envF (mem_cell hi (a k)) (s2 a k) (s0 a k))
    fun _ => ind_range _
  have both (p p' : Prop) : ind (p ∧ p') = ind p * ind p' := by
    unfold ind; by_cases p <;> by_cases p' <;> simp [*]
  have z := share_z (e := scale (sampleInBall o) (modq s.1)) fun k => small_key _ hs.1 k
  have w := share_accepts (ι := Fin (6 * 256)) (by simp) (e := scale (sampleInBall o) (modq s.2))
    (d := scale (sampleInBall o) (Common.low (image A s))) (fun k => small_key _ hs.2 k) (abs_scale_low o _) pos
  rw [Fintype.card_fin] at z w
  have ideal : 𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576, 𝔼 w,
      (fun x : Cells × Vec 5 Bool × Marks => ind ((∀ k, x.2.1 k = true) ∧ Accepts x.2.2))
        (view hi (zMarks H s mu) (lowMarks H A s mu) y w) =
      (𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576,
        ind (∀ k, zMark (scale (sampleInBall o) (modq s.1) k) (y k) = true)) *
      𝔼 w : Vec 6 Fq, ind (Accepts fun k => lowMark (scale (sampleInBall o) (modq s.2) k)
        (scale (sampleInBall o) (Common.low (image A s)) k : ℤ) (w k)) := by
    simp only [view, both, zMarks, lowMarks, e0, e1, e2, cAt, hH, scale_modq _ (Common.low _), modq, ← mul_expect,
      ← expect_mul]
  have real := expect_le_expect (s := nonce) fun y _ => le_signs (H := H) (A := A) (s := s) (mu := mu) (y := y)
  have h2 := (abs_le.1 near).1
  rw [ideal, z, show bound psiY psiF A = fine A from rfl] at h2
  have low := (mul_le_mul_of_nonneg_right rates pos).trans (((mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))).le.trans
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ (1048183 / 1048576) ^ (5 * 256))))
  rw [chance_attempt]
  simp only [view, cells_eq] at h2
  unfold nonce at *
  generalize (1048183 / 1048576 : ℝ) ^ (5 * 256) = P at h2 low
  linarith

attribute [local irreducible] energy Tests result sampleInBall
theorem refusal_le {A : Mat} {k : Pair} (hk : ShortKey k) (light : Light (low (image A k))) (hA : fine A ≤ 1 / 2 ^ 190) :
    mean (boxInt 5 (-524287) 1048575) (fun y => mean (unif Out) fun o => oneIf (¬ Tests A k (modq y) (sampleInBall o))) ≤
      .ofReal 0.9798 := by
  have law (o : Out) : chance (boxInt 5 (-524287) 1048575) (fun y => ¬ Tests A k (modq y) (sampleInBall o)) =
      1 - chance (attemptLaw (fun _ => o) A k []) (· ≠ none) := by
    rw [← chance_not, attemptLaw, run, attempt_eq, fixed_bind, fixed_sample]
    simp only [still, pure_bind, fixed_pure]
    refine Eq.trans ?_ (chance_map _ (fun y => result A k (modq y) (take 48 o) (sampleInBall o)) _).symm
    exact chance_congr fun y _ => by rw [not_not, result_none]
  rw [LowBits.mean_comm]
  simp only [mean_oneIf]
  rw [mean_unif_ofReal fun o => chance_nonneg _ _]
  refine ENNReal.ofReal_le_ofReal ?_
  have point (o : Out) : chance (boxInt 5 (-524287) 1048575) (fun y => ¬ Tests A k (modq y) (sampleInBall o)) ≤
      (1.000001 - 0.1953 * (1.531 - 0.0221 * 30.375)) +
        0.1953 * (0.0221 * 5.207e-11) * (energy (scale (sampleInBall o) (low (image A k))) : ℝ) := by
    have fc := fixedChallenge A k [] o hk
    have l := law o
    have one := chance_le_one (boxInt 5 (-524287) 1048575) fun y => ¬ Tests A k (modq y) (sampleInBall o)
    generalize (energy (scale (sampleInBall o) (low (image A k))) : ℝ) = e at fc ⊢
    generalize chance (attemptLaw (fun _ => o) A k []) (· ≠ none) = x at fc l
    generalize chance (boxInt 5 (-524287) 1048575) (fun y => ¬ Tests A k (modq y) (sampleInBall o)) = x' at l one ⊢
    by_cases c : 0 ≤ left e
    · have := fc c
      have small : (1 / 2 ^ 190 : ℝ) ≤ 0.000001 := by norm_num
      unfold left at this
      linarith
    · unfold left at c
      linarith
  refine (expect_le_expect fun o _ => point o).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect]
  have m := ballMoment (low (image A k))
  have l : (energy (low (image A k)) : ℝ) ≤ 13400000000 := by exact_mod_cast light
  linarith

variable {W : World} {μ : PMF (Rho × Mat)} {T : Settles W μ} (Z : Lazy T) {A : Mat} (hA : fine A ≤ 1 / 2 ^ 190) {k : Pair}
  (hk : ShortKey k) (light : Light (low (image A k))) (mu : Bytes)
include Z hA hk light
/-- An attempt is refused with chance at most 0.98. -/
theorem attempt_none {s : W.env.σ} {n : ℕ} (hs : Few T s n) (hn : n ≤ 2 ^ 80) :
    mean (lawWith W.env.answer (Stock.attempt W.hash 55 A k mu) s) (fun r => oneIf (r.1 = none)) ≤ .ofReal 0.98 := by
  rw [mean_attempt]
  refine (Z.two_calls hs _ _ (hit_le hA mu hn)
    (fun y o o' _ => oneIf (result A k (modq y) (take 48 o) (sampleInBall o') = none))
    (fun y o => oneIf (¬ Tests A k (modq y) (sampleInBall o)))
    (fun _ _ _ _ => oneIf_le_one _) fun _ _ _ _ _ => oneIf_mono result_none.1).trans ?_
  refine (add_le_add (add_le_add (refusal_le hk light hA) (seed_le hn)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- The loop gives up with chance at most `0.98^L`. -/
theorem loop_none (L : ℕ) {s : W.env.σ} {n : ℕ} (hs : Few T s n) (hn : n + 2 * L ≤ 2 ^ 80) :
    mean (lawWith W.env.answer (firstSome (Stock.attempt W.hash 55 A k mu) L) s) (fun r => oneIf (r.1 = none)) ≤
      .ofReal 0.98 ^ L := by
  induction L generalizing s n with
  | zero => exact (LowBits.mean_le fun _ _ => oneIf_le_one _).trans (pow_zero _).ge
  | succ L ih =>
    rw [firstSome, LowBits.lawWith_bind, LowBits.mean_bind]
    refine le_trans (mean_mono_on (g := fun r => .ofReal 0.98 ^ L * oneIf (r.1 = none)) fun r hr => ?_) ?_
    · have few := adds_attempt Z A k mu s n hs r hr
      obtain ⟨x, s'⟩ := r
      cases x with
      | none => exact (ih few (by omega)).trans (by simp [oneIf])
      | some σ => exact (LowBits.mean_pure ..).trans_le (by simp [oneIf])
    · rw [LowBits.mean_mul, pow_succ]
      exact mul_le_mul_right (attempt_none Z hA hk light mu hs (by omega)) _
end Common.LowBits.Sharp
