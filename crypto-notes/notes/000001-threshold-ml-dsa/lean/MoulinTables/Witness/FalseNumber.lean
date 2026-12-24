import MoulinTables.Witness.Side
import MoulinTables.Witness.Tail
import MoulinTables.Proof.Known
import MoulinTables.Witness.Shifts
import MoulinTables.Proof.Honest.Pass

/-! # Control: a verdict on a false number reads the key -/
noncomputable section
namespace MoulinTables.Witness
open Common Finset Classical Real Threshold
open MoulinCores (Chal bits)
open scoped ENNReal
variable {m : ℕ} (s : Pair) (r : Cover m) (φ : Face m) (c : Chal) (D : Fp)

/-- The nonce `x` under the public cover `r`. -/
def nonceOf (x : Pair) : Nonce m := ⟨r, x, (fun i => (product x s i : Short)) - ∑ U, r.known U - r.reply, 0⟩
/-- The hidden piece that the true number `D` fixes. -/
def pieceOf (x : Pair) : Fp := D - statistic s (nonceOf s r x) c - ∑ U, (φ.known U).1 - widened φ.reply
/-- The chance over the coin and the hidden `υ` that the verdict bit `j` is 1, for the nonce `x` and the true number `D`. -/
def passAt (j : ℤ) (x : Pair) : ℝ≥0∞ := (do pure (← unif Fp, ← Row.three.coin) : PMF (Fp × ℕ × ℕ)).toOuterMeasure
  {y | (Kit.mk φ (pieceOf s r φ c D x, y.1) y.2).Passes .three j}
/-- The same in the mean over the nonce, given all public values. -/
def passes (j : ℤ) : ℝ≥0∞ := mean Row.three.table (passAt s r φ c D j)
/-- The level at the index `j`, as a share of the circle. -/
def levelAt (j : ℤ) : ℝ := j / 128 - D.val / prime + knownError r φ c
/-- A short shift of weighted length 1,500 or more. -/
def Long (ν : Pair) : Prop := ShortShift ν ∧ 1500 ^ 2 ≤ ∑ i, ν.1 i ^ 2 + 12 * ∑ i, ν.2 i ^ 2

variable {s r φ c D}
theorem passAt_eq (hc : Fit c) (hν : ShortShift (shift c s)) (j : ℤ) (x : Pair) : ∃ τ : Fp → ℤ,
    (∀ υ, |(τ υ : ℝ) / 2 ^ 22 - (levelAt r φ c D j - logRatio .three (shift c s) x / Row.three.circle)| ≤ 2.4e-7) ∧
    passAt s r φ c D j x = mean (unif Fp) fun υ => Row.three.coin.toOuterMeasure {E | Row.three.At (τ υ) E} := by
  obtain ⟨M, δ, hδ, e⟩ := threshold s hc (nonceOf s r x) φ (pieceOf s r φ c D x) hν (by simp only [nonceOf]; abel) D (by
    simp only [pieceOf, Kit.mask]; ring)
  refine ⟨fun υ => _, fun υ => ?_, by simp only [passAt, ← mean_ind, mean_bind', mean_pure', passes_iff _ _ _ M]; rfl⟩
  rw [e υ j]
  have a := abs_le.1 (scaled_abs (pieceOf s r φ c D x) υ); have b := abs_le.1 hδ
  simp only [levelAt, nonceOf]
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- If the level lies just under zero, the verdict always passes under a zero shift, and fails with a chance of `2^-12` or more under a long one. -/
theorem level_left (hc : Fit c) {j : ℤ} (lo : -0.008 ≤ levelAt r φ c D j) (hi : levelAt r φ c D j ≤ -1e-6) (s : Pair) :
    (shift c s = 0 → passes s r φ c D j = 1) ∧ (Long (shift c s) → passes s r φ c D j ≤ .ofReal (1 - 1 / 2 ^ 12)) := by
  have L0 := le_circle; have L1 := circle_le
  have top (τ) : Row.three.coin.toOuterMeasure {E | Row.three.At τ E} ≠ ⊤ :=
    ((MoulinCores.Threshold.chance_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  have w : (2 ^ 22 / Row.three.cells * Row.three.top : ℕ) = 2 ^ 15 * 123 ∧ (2 ^ 22 / Row.three.cells * Row.three.k₀ : ℕ) = 2 ^ 15 * 4 := by decide
  constructor
  · intro h
    rw [passes, mean_congr _ (g' := fun _ => 1) fun x _ => ?_, mean_const]
    obtain ⟨τ, e, b⟩ := passAt_eq (r := r) (φ := φ) (D := D) hc (show ShortShift (shift c s) by rw [h]; simp [ShortShift, size]) j x
    rw [b, mean_congr _ (g' := fun _ => 1) fun υ _ => ?_, mean_const]
    have e := abs_le.1 (e υ)
    rw [h, show logRatio .three 0 x = 0 by simp [logRatio], zero_div] at e
    have t0 : τ υ ≤ 0 := by have : (τ υ : ℝ) ≤ 0 := by linarith [e.2]
                            exact_mod_cast this
    have t1 : -(2 ^ 15 * 4) ≤ τ υ := by have : (-(2 ^ 15 * 4) : ℝ) ≤ τ υ := by linarith [e.1]
                                        exact_mod_cast this
    rw [← ENNReal.ofReal_toReal (top _), (chance_at coinTail .three (τ := τ υ) (t0.trans (Int.natCast_nonneg _))).2.2 (by rw [w.2]; exact t1) t0,
      ENNReal.ofReal_one]
  · rintro ⟨hν, long⟩
    have key (x : Pair) : passAt s r φ c D j x + .ofReal 0.0069 * ind (logRatio .three (shift c s) x ≤ -0.019) ≤
        1 + ind (logRatio .three (shift c s) x < -Row.three.farEnd 0) := by
      have one : passAt s r φ c D j x ≤ 1 := MoulinCores.Threshold.chance_le_one _ _
      by_cases f : logRatio .three (shift c s) x < -Row.three.farEnd 0
      · rw [ind_pos f]
        exact add_le_add one (mul_le_one' (ENNReal.ofReal_le_one.2 (by norm_num)) (ind_le_one _))
      by_cases hx : logRatio .three (shift c s) x ≤ -0.019
      swap
      · rw [ind_neg hx, mul_zero, add_zero]; exact one.trans le_self_add
      obtain ⟨τ, e, b⟩ := passAt_eq (r := r) (φ := φ) (D := D) hc hν j x
      rw [ind_pos hx, mul_one, b]
      refine le_add_right ((add_le_add (mean_le _ (c := .ofReal 0.9931) fun υ _ => ?_) le_rfl).trans ?_)
      · have e := abs_le.1 (e υ)
        have lv : 0 ≤ Row.three.level := by have := (steps_pos .three).1; rw [Row.level]; positivity
        have b14 := MoulinCores.bits_pos 14
        rw [Row.farEnd, not_lt, show (Row.three.top : ℝ) = 123 by norm_num [Row.top, Row.cells, Row.k₀],
          show (Row.three.cells : ℝ) = 128 by norm_num [Row.cells]] at f
        clear b hν long
        generalize logRatio .three (shift c s) x = θ at e f hx
        have e' : θ = θ / Row.three.circle * Row.three.circle := by field_simp
        generalize θ / Row.three.circle = u at e e'
        have t1 : τ υ ≤ 2 ^ 15 * 123 := by
          have : -(123 / 128) ≤ u := le_of_mul_le_mul_right (by linarith) (show 0 < Row.three.circle by linarith)
          have : (τ υ : ℝ) ≤ 2 ^ 15 * 123 := by linarith [e.2]
          exact_mod_cast this
        have u := (chance_at coinTail .three (τ := τ υ) (by rw [w.1]; exact t1)).1
        have x1 : exp (-(τ υ * Row.three.circle / 2 ^ 22)) ≤ 0.99305 := by
          refine (exp_le_exp.2 (show _ ≤ (-0.007 : ℝ) by nlinarith [e.1])).trans ?_
          have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -0.007) (by norm_num [abs_le]))).2
          norm_num at this ⊢; linarith
        rw [← ENNReal.ofReal_toReal (top _)]
        exact ENNReal.ofReal_le_ofReal (u.trans (by nlinarith [tail_le, MoulinCores.bits_pos Row.three.tailBits]))
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; exact ENNReal.ofReal_le_one.2 (by norm_num)
    have all := mean_mono Row.three.table fun x _ => key x
    rw [mean_add, mean_add, mean_mul, mean_const, mean_ind _ fun x => logRatio .three (shift c s) x < -Row.three.farEnd 0] at all
    have all := le_trans (add_le_add le_rfl (mul_le_mul_right (long_side hν long) _))
      (all.trans (add_le_add le_rfl (Moment.far_le (r := .three) hν (ω₀ := 0) (by norm_num [Row.mostWide]))))
    have b : bits Row.three.farBits = 1 / 2 ^ 160 := by rw [show Row.three.farBits = (160 : ℕ) by norm_num [Row.farBits]]; exact MoulinCores.bits_natCast 160
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (MoulinCores.bits_pos _).le] at all
    refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top all).trans ?_
    rw [← ENNReal.ofReal_sub _ (by norm_num), b]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- For contrast: at the true number and a kit with small known errors, the verdict passes with a chance of at most 0.59 under each key with a short shift. -/
theorem true_number (hm : m + 1 ≤ mostSeeds) (hc : Fit c) (small : φ.Small) (hν : ShortShift (shift c s)) :
    passes s r φ c D (index m D) ≤ .ofReal 0.59 := by
  have lv : 0.532 ≤ Row.three.level := by
    have : √Row.three.v₁ ≤ 1.633 := sqrt_le_iff.2 (by norm_num [Row.v₁, Row.v₂])
    have p : 0 < √Row.three.v₁ := sqrt_pos.2 (steps_pos .three).2.2.1
    rw [Row.level, ← mul_div_assoc, le_div_iff₀ (mul_pos p (steps_pos .three).1)]
    norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n] at this ⊢; linarith
  have ex : exp (-Row.three.level) ≤ 0.5876 := by
    refine (exp_le_exp.2 (show _ ≤ -(0.532 : ℝ) by linarith)).trans ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 6)
  have ε : bits Row.three.testBits ≤ 1 / 2 ^ 42 := Honest.bits_le (n := 42) (by norm_num [Row.testBits])
  have ε0 := MoulinCores.bits_pos Row.three.testBits
  have N := tilt_near .three hν
  have far := Moment.far_le (r := .three) hν (Honest.widest_le hm)
  have key (x : Pair) : passAt s r φ c D (index m D) x ≤ .ofReal 0.588 * .ofReal (exp (logRatio .three (shift c s) x)) +
      ind (logRatio .three (shift c s) x < -Row.three.farEnd (widest m)) := by
    by_cases f : logRatio .three (shift c s) x < -Row.three.farEnd (widest m)
    · rw [ind_pos f]; exact (MoulinCores.Threshold.chance_le_one _ _).trans le_add_self
    have v := verdict coinTail knownErrors m s c (nonceOf s r x) φ (pieceOf s r φ c D x) hm hc hν small (by simp only [nonceOf]; abel)
    rw [show statistic s (nonceOf s r x) c + (Kit.mk φ (pieceOf s r φ c D x, 0) 0).mask = D by simp only [pieceOf, Kit.mask]; ring] at v
    refine le_add_right ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_toReal (a := passAt ..)
      ((MoulinCores.Threshold.chance_le_one _ _).trans_lt ENNReal.one_lt_top).ne]
    refine ENNReal.ofReal_le_ofReal ((v.2 (not_lt.1 f)).1.trans ?_)
    have := v.1.2.trans ex
    have p := exp_pos (logRatio .three (shift c s) x)
    calc _ ≤ 0.5876 * exp (logRatio .three (shift c s) x) * (1 + 1 / 2 ^ 42) := by gcongr; exact le_rfl
      _ ≤ _ := by nlinarith
  refine (mean_mono _ fun x _ => key x).trans ?_
  have b : bits Row.three.farBits = 1 / 2 ^ 160 := by rw [show Row.three.farBits = (160 : ℕ) by norm_num [Row.farBits]]; exact MoulinCores.bits_natCast 160
  have fin := ((table_mgf .three (shift c s) 1).trans_lt ENNReal.ofReal_lt_top).ne
  simp only [one_mul] at fin
  rw [mean_add, mean_mul, mean_ind, ← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (by norm_num)]
  refine (add_le_add le_rfl far).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (MoulinCores.bits_pos _).le, b]
  rw [tiltTotal] at N
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 N).2])

/-- Each cell is the index of some number. -/
theorem exists_index (m : ℕ) (j : ℤ) : ∃ D' : Fp, (index m D' - j) % 128 = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, lead m = n / 2 ^ 40 := ⟨_, rfl⟩
  set k := ⌈(n : ℝ) / 2 ^ 33⌉
  obtain ⟨t, t0, ht⟩ : ∃ t : ℕ, t < 128 ∧ (k + t - j) % 128 = 0 := ⟨((j - k) % 128).toNat, by omega, by omega⟩
  refine ⟨(prime * t / 128 : ℕ), ?_⟩
  have lt : prime * t / 128 < prime := by simp only [prime, q]; omega
  have a : (128 * (prime * t / 128 : ℕ) : ℝ) ≤ prime * t := by exact_mod_cast Nat.mul_div_le _ _
  have b : (prime * t : ℝ) < 128 * (prime * t / 128 : ℕ) + 128 := by exact_mod_cast Nat.lt_mul_div_succ _ (by norm_num)
  have k0 : (n : ℝ) / 2 ^ 33 ≤ k := Int.le_ceil _
  have k1 : (k - 1) * 2 ^ 33 + 1 ≤ n := by
    have : (k : ℝ) < n / 2 ^ 33 + 1 := Int.ceil_lt_add_one _
    have : (((k - 1) * 2 ^ 33 : ℤ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this
  have k1 : ((k : ℝ) - 1) * 2 ^ 33 + 1 ≤ n := by exact_mod_cast k1
  have : index m (prime * t / 128 : ℕ) = k + t := by
    rw [index, ZMod.val_cast_of_lt lt, hn, Int.ceil_eq_iff]
    generalize ((prime * t / 128 : ℕ) : ℝ) = y at a b
    norm_num [prime] at a b ⊢
    constructor <;> linarith
  rw [this, ht]

/-- **Control.** Let the verdict be read at a reported number `D'` with no test of its truth. For all public values and each true number `D`, some `D'` that reads no
key makes the verdict pass for sure under each key with a zero shift, and fail with a chance of `2^-12` or more under each key with a long shift.
By hand, a zero shift under a challenge other than 0 means the zero key, so this parts the zero key from keys with long shifts, and not two likely keys. -/
theorem false_number (r : Cover m) (φ : Face m) {c : Chal} (hc : Fit c) (D : Fp) : ∃ D' : Fp, ∀ s,
    (shift c s = 0 → passes s r φ c D (index m D') = 1) ∧ (Long (shift c s) → passes s r φ c D (index m D') ≤ .ofReal (1 - 1 / 2 ^ 12)) := by
  set j := ⌊128 * ((D.val : ℝ) / prime - knownError r φ c - 1e-6)⌋
  obtain ⟨D', h⟩ := exists_index m j
  have a : (j : ℝ) ≤ 128 * ((D.val : ℝ) / prime - knownError r φ c - 1e-6) := Int.floor_le _
  have b : 128 * ((D.val : ℝ) / prime - knownError r φ c - 1e-6) < j + 1 := Int.lt_floor_add_one _
  have e (κ : Kit m) : κ.Passes .three (index m D') ↔ κ.Passes .three j := by simp only [Kit.Passes, Row.cells, Row.k₀]; omega
  refine ⟨D', fun s => ?_⟩
  have : passes s r φ c D (index m D') = passes s r φ c D j := by unfold passes passAt; simp only [e]
  rw [this]
  exact level_left hc (by rw [levelAt]; linarith) (by rw [levelAt]; linarith) s

/-- Long shifts are the rule: a short key that passes its test with `Γ₀ ≥ 110,000` (the mean is 131,413) has a long shift under each admitted challenge of 49 signs. -/
theorem long_of_test (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (hk : KeyTest s) (h0 : 110000 ≤ gram s 0) (hc : Fit c) (full : ∑ i, c i * c i = 49) :
    Long (shift c s) := by
  refine ⟨shifts s c h₁ h₂ hk hc, ?_⟩
  rw [square_gram, Negacyclic.dot_self_conj (Negacyclic.conj_mul_conj c) (conj_gram s), ← Negacyclic.dot_eq c c, full]
  have h4 := sum_mul_sq_le_sq_mul_sq (univ.filter fun i : Fin 256 => 1 ≤ i.val ∧ i.val ≤ 127) (Negacyclic.mul c (Negacyclic.conj c)) (gram s)
  have h6 := h4.trans (mul_le_mul hc.1 hk.2 (sum_nonneg fun i _ => sq_nonneg _) (by norm_num))
  generalize ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, Negacyclic.mul c (Negacyclic.conj c) i * gram s i = y at h6 ⊢
  have h7 : -1546350 ≤ y := by nlinarith
  omega
/-- **Witness.** One fit challenge has a zero shift under the zero key, and a long shift under a short key that passes its test. -/
theorem long_met : ∃ c s, Fit c ∧ shift c 0 = 0 ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ KeyTest s ∧ Long (shift c s) := by
  obtain ⟨a, b, k, f, -, sh, w⟩ := near_limit
  refine ⟨edgeChallenge, alignedKey, f, ?_, a, b, k, sh, le_of_le_of_eq (by norm_num) w.symm⟩
  exact Prod.ext (funext fun i => by simp [shift, scale, ringMul]) (funext fun i => by simp [shift, scale, ringMul])

end MoulinTables.Witness
