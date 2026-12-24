import MoulinTables.Proof.Two.Threshold
import MoulinTables.Proof.Two.Errors

/-! # Lemma 5 in two rounds -/
noncomputable section
namespace MoulinTables.Two
open Common Finset Scatter
open MoulinCores (Chal bits)
open MoulinCores.Threshold (bits_nat bits_pos bits_pow)
open scoped ENNReal
variable {r : Row} {m : ℕ}

theorem abs_slip {a : ℕ} [NeZero a] (b : ℕ) (x : ZMod a × ZMod a) : |slip b x| ≤ 1 := by
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have e := Nat.div_add_mod (b * x.1.val + x.2.val) a
  have h1 : (((b * x.1.val + x.2.val) % a : ℕ) : ℝ) ≤ a := Nat.cast_le.2 (Nat.mod_lt _ ha).le
  have h2 : (x.2.val : ℝ) ≤ a := Nat.cast_le.2 (ZMod.val_lt _).le
  unfold slip scaled
  generalize (b * x.1.val + x.2.val) % a = r', (b * x.1.val + x.2.val) / a = k at *
  have e' : (a * k + r' : ℝ) = b * x.1.val + x.2.val := by exact_mod_cast e
  have r0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ x.2.val := Nat.cast_nonneg _
  rw [show (k : ℝ) - b * x.1.val / a = (x.2.val - r') / a by field_simp; linarith, abs_le, le_div_iff₀ a0, div_le_iff₀ a0]
  constructor <;> linarith
/-- The second term may read the first value. -/
theorem sub_after {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {g : α → ℝ} {g' : α → β → ℝ} {w w' : ℝ}
    (h : Sub (unif α) g w) (h' : ∀ a, Sub (unif β) (g' a) w') : Sub (unif (α × β)) (fun x => g x.1 + g' x.1 x.2) (w + w') := fun t => by
  rw [mean_unif_prod]
  simp only [mul_add, Real.exp_add, add_div, ENNReal.ofReal_mul (Real.exp_pos _).le, mean_mul]
  refine (mean_mono _ fun a _ => (mul_le_mul_right (h' a t) _).trans_eq (mul_comm _ _)).trans ?_
  rw [mean_mul, mul_comm]
  exact mul_le_mul_left (h t) _
/-- A lower bound on an exponential moment, from the upper bound at the opposite sign. -/
theorem sub_lower {α : Type} {μ : PMF α} {g : α → ℝ} {w : ℝ} (h : Sub μ g w) (t : ℝ) :
    .ofReal (2 - Real.exp (t ^ 2 * w / 8)) ≤ mean μ fun a => .ofReal (Real.exp (t * g a)) := by
  have := h (-t)
  rw [neg_sq] at this
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, tsub_le_iff_right]
  refine le_trans ?_ (add_le_add_right this _)
  rw [← mean_add, ← mean_const μ (.ofReal 2)]
  refine mean_mono _ fun a _ => ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (t * g a), Real.add_one_le_exp (-t * g a)])

theorem sub_hidden {c : Chal} (hc : Fit c) (t : Attempt r m) (v : Fm m) :
    Sub (unif (Piece r m)) (t.hiddenError c v) (1 / 2 ^ 44 + 7450 / modulus m ^ 2) := by
  have M := modulus_pos m
  have a := sub_after (Sub.pi fun i => (sub_slip (modulus m) (t.hidden.1 i)).scale (-(c i / modulus m))) fun x =>
    sub_after (Sub.pi fun i => (sub_slip (modulus m) (t.hidden.2.1 i)).scale (-(weight c i / modulus m))) fun y =>
      (sub_slip (2 ^ 22) (t.rest c v x y)).scale (1 / 2 ^ 22)
  refine (a.congr fun υ => ?_).mono ?_
  · simp only [Attempt.hiddenError, weigh, add_div, sum_div, neg_mul, sum_neg_distrib, div_mul_eq_mul_div]; ring
  · simp only [mul_one, neg_sq, div_pow, ← sum_div]
    rw [← add_assoc, ← add_div, add_comm]
    exact add_le_add (by norm_num) (div_le_div_of_nonneg_right (weights_sq hc) (by positivity))
theorem abs_hidden {c : Chal} (hc : Fit c) (t : Attempt r m) (v : Fm m) (υ : Piece r m) : |t.hiddenError c v υ| ≤ 9.7e-6 := by
  have M := modulus_ge m
  have a := abs_weigh hc (u := fun i => slip (modulus m) (t.hidden.1 i, υ.1 i)) (g := fun i => slip (modulus m) (t.hidden.2.1 i, υ.2.1 i))
    zero_le_one (fun i => abs_slip _ _) fun i => abs_slip _ _
  have b := abs_slip (2 ^ 22) (t.rest c v υ.1 υ.2.1, υ.2.2)
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos (modulus_pos m), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 22)]
  refine (add_le_add (div_le_div_of_nonneg_right b (by positivity)) (div_le_div₀ (by norm_num) a (by norm_num) M)).trans (by norm_num)

theorem circle_le (r : Row) : r.circle ≤ 2.98 ∧ (r = .twoSmall → r.circle ≤ 1.713) := by
  refine ⟨?_, ?_⟩
  · cases r <;> norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
  · rintro rfl; norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
theorem bits_anti {x y : ℝ} (h : x ≤ y) : bits y ≤ bits x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)
/-- The error of the test holds that of the coin and the moment of the hidden errors. -/
theorem room (hr : r ≠ .three) (m : ℕ) : ∃ w : ℝ, r.circle ^ 2 * (1 / 2 ^ 44 + 7450 / modulus m ^ 2) / 8 ≤ w ∧ w ≤ 1e-12 ∧
    bits r.tailBits + w + 1e-15 ≤ bits r.testBits ∧ bits r.tailBits ≤ 1e-12 := by
  have M := modulus_ge m
  have L0 := r.circle_pos
  have W : (1 : ℝ) / 2 ^ 44 + 7450 / modulus m ^ 2 ≤ 8.82e-13 :=
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) M 2))).trans (by norm_num)
  have a : bits 41.6 ≤ 3.01e-13 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [bits_pow, show (41.6 : ℝ) * (5 : ℕ) = (208 : ℕ) by norm_num, bits_nat]; norm_num
  have b : 1.37e-12 ≤ bits 39.4 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (bits_pos _).le ?_
    rw [bits_pow, show (39.4 : ℝ) * (5 : ℕ) = (197 : ℕ) by norm_num, bits_nat]; norm_num
  have a' : bits 43 ≤ 1.14e-13 := by rw [show (43 : ℝ) = (43 : ℕ) by norm_num, bits_nat]; norm_num
  have b' : 4.5e-13 ≤ bits 41 := by rw [show (41 : ℝ) = (41 : ℕ) by norm_num, bits_nat]; norm_num
  have up {x : ℝ} (hx : r.circle ≤ x) : r.circle ^ 2 * (1 / 2 ^ 44 + 7450 / modulus m ^ 2) / 8 ≤ x ^ 2 * 8.82e-13 / 8 := by gcongr
  by_cases s : r = .twoSmall
  · have t : bits r.tailBits ≤ bits 43 := bits_anti (by rw [s]; norm_num [Row.tailBits])
    have e : r.testBits = 41 := by rw [s]; rfl
    exact ⟨3.3e-13, (up ((circle_le r).2 s)).trans (by norm_num), by norm_num, by rw [e]; linarith, by linarith⟩
  · have t : bits r.tailBits ≤ bits 41.6 := bits_anti (by cases r <;> norm_num [Row.tailBits])
    have e : r.testBits = 39.4 := by cases r <;> first | rfl | contradiction
    exact ⟨9.8e-13, (up (circle_le r).1).trans (by norm_num), by norm_num, by rw [e]; linarith, by linarith⟩

theorem scatter_le (h : m + 1 ≤ mostSeeds) : scatter m ≤ 0.0102 ∧ (m + 1 < 2 ^ 15 → scatter m ≤ 0.00186) := by
  have small (s : m + 1 < 2 ^ 15) : scatter m ≤ 0.00186 := by
    have M : modulus m = 95041567 := by unfold modulus primes; rw [if_pos s]; decide
    have n : (m : ℝ) + 1 ≤ 2 ^ 15 := by exact_mod_cast s.le
    have : √((m + 1) * (1 / 2 ^ 44 + 7450 / (modulus m : ℝ) ^ 2)) ≤ 1.7e-4 := Real.sqrt_le_iff.2 ⟨by norm_num,
      (mul_le_mul_of_nonneg_right n (by positivity)).trans (by rw [M]; norm_num)⟩
    rw [scatter]; linarith
  refine ⟨?_, small⟩
  by_cases s : m + 1 < 2 ^ 15
  · linarith [small s]
  · have M : modulus m = 259106347 := by unfold modulus primes; rw [if_neg s]; decide
    have n : (m : ℝ) + 1 ≤ 5200300 := by exact_mod_cast h
    have : √((m + 1) * (1 / 2 ^ 44 + 7450 / (modulus m : ℝ) ^ 2)) ≤ 9.35e-4 := Real.sqrt_le_iff.2 ⟨by norm_num,
      (mul_le_mul_of_nonneg_right n (by positivity)).trans (by rw [M]; norm_num)⟩
    rw [scatter]; linarith
theorem margin_le (r : Row) (m : ℕ) : margin r m ≤ r.circle * (scatter m + 4.8e-6) := by
  have L := r.circle_pos
  have a := (Int.ceil_lt_add_one (2 ^ 40 * (r.level / r.circle + scatter m + 448 / modulus m))).le
  have b : (448 : ℝ) / modulus m ≤ 448 / 95041567 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (modulus_ge m)
  have : lead r m ≤ r.level / r.circle + (scatter m + 4.8e-6) := by rw [lead, div_le_iff₀ (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_left this L.le
  rw [mul_add, mul_div_cancel₀ _ L.ne'] at this
  rw [margin]; linarith
theorem widest_le {p' : ℕ} (h : Fits r m p') : widest r m p' ≤ r.mostWide := by
  have L0 := r.circle_pos
  have η := margin_le r m
  obtain ⟨s0, s1⟩ := scatter_le h.2.1
  have bound {L s : ℝ} {n : ℕ} (hL : r.circle ≤ L) (hs : scatter m ≤ s) (s' : 0 ≤ s) (hn : n ≤ p') (n0 : 0 < n) :
      widest r m p' ≤ L / r.cells + 2 * (L * (s + 4.8e-6)) + 5 * L / n := by
    have G := r.cells_pos
    have : r.circle * (scatter m + 4.8e-6) ≤ L * (s + 4.8e-6) :=
      (mul_le_mul_of_nonneg_left (by linarith) L0.le).trans (mul_le_mul_of_nonneg_right hL (by positivity))
    have n1 : (n : ℝ) ≤ p' := by exact_mod_cast hn
    have n2 : (0 : ℝ) < n := by exact_mod_cast n0
    have a : r.circle / r.cells ≤ L / r.cells := by gcongr
    have b : 5 * r.circle / p' ≤ 5 * L / n := div_le_div₀ (by linarith) (by linarith) n2 n1
    rw [widest]; linarith
  by_cases s : r = .twoSmall
  · refine (bound ((circle_le r).2 s) (s1 (h.2.2.2 s).1) (by norm_num) (h.2.2.2 s).2 (by norm_num)).trans ?_
    rw [s]; norm_num [Row.cells, Row.mostWide]
  · refine (bound (circle_le r).1 s0 (by norm_num) h.2.2.1 (by norm_num)).trans ?_
    have := h.1
    cases r <;> first | contradiction | norm_num [Row.cells, Row.mostWide]

/-- The error from `g₀/P`. -/
theorem drift {S : ℤ} (h0 : 0 ≤ S) (h1 : S ≤ 3140 ^ 2) (r : Row) :
    0 ≤ r.circle * (S / (2 * r.k₁ * q * prime)) ∧ r.circle * (S / (2 * r.k₁ * q * prime)) ≤ 1e-17 := by
  have den : (0 : ℝ) ≤ 2 * r.k₁ * q * prime :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have d0 : (0 : ℝ) ≤ S / (2 * r.k₁ * q * prime) := div_nonneg (by exact_mod_cast h0) den
  have d1 : (S : ℝ) / (2 * r.k₁ * q * prime) ≤ 3e-18 := by
    refine (div_le_div_of_nonneg_right (show (S : ℝ) ≤ 3140 ^ 2 by exact_mod_cast h1) den).trans ?_
    cases r <;> norm_num [Row.k₁, Row.k₂, prime]
  exact ⟨mul_nonneg r.circle_pos.le d0, (mul_le_mul (circle_le r).1 d1 d0 (by norm_num)).trans (by norm_num)⟩
/-- The exponential moment of the hidden errors, with a small shift `d`. -/
theorem moment {α : Type} {μ : PMF α} {g : α → ℝ} {u w L d : ℝ} (sub : Sub μ g u) (u0 : 0 ≤ u) (W0 : L ^ 2 * u / 8 ≤ w) (W1 : w ≤ 1e-12)
    (d0 : 0 ≤ d) (d1 : d ≤ 1e-17) : .ofReal (1 - w - 2e-17) ≤ (mean μ fun a => .ofReal (Real.exp (L * g a + d))) ∧
      (mean μ fun a => .ofReal (Real.exp (L * g a + d))) ≤ .ofReal (1 + w + 2e-17) := by
  have pos : 0 ≤ L ^ 2 * u / 8 := by positivity
  have ex {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ w + 1e-17) : Real.exp y ≤ 1 + w + 2e-17 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg y0]; linarith))).2
    nlinarith
  have prod (a) : ENNReal.ofReal (Real.exp (L * g a + d)) = .ofReal (Real.exp d) * .ofReal (Real.exp (L * g a)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]
  simp only [prod, mean_mul]
  refine ⟨le_trans ?_ (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp d0))), (mul_le_mul_right (sub L) _).trans ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (by linarith [ex pos (by linarith)])).trans (sub_lower sub L)
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (ex (by linarith) (by linarith))
theorem errors_add {t w ε : ℝ} (t0 : 0 < t) (t1 : t ≤ 1e-12) (w0 : 0 ≤ w) (w1 : w ≤ 1e-12) (h : t + w + 1e-15 ≤ ε) :
    (1 + t) * (1 + w + 2e-17) ≤ 1 + ε ∧ 1 - ε ≤ (1 - t) * (1 - w - 2e-17) := by constructor <;> nlinarith
/-- The chance of a pass, as a mean over the hidden `υ`. -/
theorem chance_eq (t : Attempt r m) (c : Chal) (v : Fm m) (j : ℤ) (M : Piece r m → ℤ) :
    (do pure (← unif (Piece r m), ← r.coin) : PMF (Piece r m × ℕ × ℕ)).toOuterMeasure {y | (t.at c v y.1 y.2).Passes j} =
      mean (unif (Piece r m)) fun υ => r.coin.toOuterMeasure {E | r.At ((2 ^ 22 / r.cells : ℕ) * j - (t.at c v υ 0).base - 2 ^ 22 * M υ) E} := by
  have this (υ E) : (t.at c v υ E).Passes j ↔ r.At ((2 ^ 22 / r.cells : ℕ) * j - (t.at c v υ 0).base - 2 ^ 22 * M υ) E := by
    rw [passes_iff _ _ (M υ), at_base, at_base]; rfl
  simp only [← mean_ind, mean_bind', mean_pure', this]

theorem verdict (h : CoinTail) : Verdict := by
  intro r m p' s c t v fits hc hν small ht rate θ ε ω₀ b
  choose M e using fun υ => threshold s c t ht v υ 0
  have L0 := r.circle_pos
  have known := abs_le.1 ((knownErrors r m c hc).2 t.toCover small)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = arc r p' v / r.cells - v.val / modulus m - lead r m := ⟨_, rfl⟩
  have g0 := Int.fract_nonneg x
  have g1 : Int.fract x ≤ 1 / r.cells + 5 / p' := hx ▸ gap_le r fits.2.2.1 v
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = r.circle * (lead r m + Int.fract x + t.error c) - r.level := ⟨_, rfl⟩
  have hr : rate = Real.exp (-r.level - ω) := by rw [hω, hx]; exact congrArg Real.exp (by ring)
  have split : ω = margin r m + r.circle * Int.fract x + r.circle * t.error c := by rw [hω, margin]; ring
  have k0 : -margin r m ≤ r.circle * t.error c := by
    have := mul_le_mul_of_nonneg_left known.1 L0.le
    rwa [mul_neg, mul_div_cancel₀ _ L0.ne'] at this
  have k1 : r.circle * t.error c ≤ margin r m := by
    have := mul_le_mul_of_nonneg_left known.2 L0.le
    rwa [mul_div_cancel₀ _ L0.ne'] at this
  have w0 : 0 ≤ ω := by linarith [mul_nonneg L0.le g0]
  have w1 : ω ≤ widest r m p' := by
    have := mul_le_mul_of_nonneg_left g1 L0.le
    rw [mul_add, mul_one_div, ← mul_div_assoc, mul_comm _ (5 : ℝ)] at this
    rw [widest]; linarith
  refine ⟨widest_le fits, ⟨by rw [hr]; exact Real.exp_le_exp.2 (sub_le_sub_left w1 _), by rw [hr]; exact Real.exp_le_exp.2 (sub_le_self _ w0)⟩,
    fun far => ?_⟩
  obtain ⟨D0, D1⟩ := drift (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))) hν.1 r
  generalize ((∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 : ℤ) : ℝ) / (2 * r.k₁ * q * prime) = δ at e D0 D1
  obtain ⟨w, W0, W1, W2, W3⟩ := room fits.1 m
  have u0 : (0 : ℝ) ≤ 1 / 2 ^ 44 + 7450 / modulus m ^ 2 := add_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg _))
  have w' : 0 ≤ w := le_trans (div_nonneg (mul_nonneg (sq_nonneg _) u0) (by norm_num)) W0
  obtain ⟨lo, hi⟩ := moment (sub_hidden hc t v) u0 W0 W1 D0 D1
  obtain ⟨up, down⟩ := errors_add (bits_pos r.tailBits) W3 w' W1 W2
  simp only [b]
  rw [chance_eq t c v _ fun υ => M υ + ⌊x⌋, hr]
  refine last_step h r (unif (Piece r m)) _ _ (fun υ => ?_) (fun υ => ?_) w0 w1 lo hi (by linarith only [w']) up down
    (by linarith only [w', W2]) far
  · have e' := e υ (arc r p' v)
    generalize ((2 ^ 22 / r.cells : ℕ) : ℤ) * arc r p' v - (t.at c v υ 0).base = z at e' ⊢
    have : ((z - 2 ^ 22 * (M υ + ⌊x⌋) : ℤ) : ℝ) / 2 ^ 22 = ((z - 2 ^ 22 * M υ : ℤ) : ℝ) / 2 ^ 22 - ⌊x⌋ := by push_cast; ring
    rw [mul_div_right_comm, this, e', hω, Int.fract]
    generalize (⌊x⌋ : ℝ) = n
    rw [hx]
    change _ = _ - logRatio r (shift c s) t.x - _
    field_simp
    ring
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos L0, abs_of_nonneg D0, show bits 15 = 1 / 2 ^ 15 by exact_mod_cast bits_nat 15]
    linarith only [D1, mul_le_mul (circle_le r).1 (abs_hidden hc t v υ) (abs_nonneg _) (by norm_num)]

end MoulinTables.Two
