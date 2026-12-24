import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The ring Z[x]/(x^d+1): coefficients, values at the complex roots, Parseval's identity,
and the integer test on randomizers. -/
open Polynomial Finset
namespace ListRejectionSig.Shift.Concrete

variable (d : ℕ) [NeZero d]

theorem monic : (X ^ d + 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (NeZero.ne d)

abbrev R : Type := AdjoinRoot (X ^ d + 1 : ℤ[X])

variable {d}

/-- the coefficient of x^u -/
noncomputable def co (a : R d) (u : ℕ) : ℤ := (AdjoinRoot.modByMonicHom (monic d) a).coeff u

/-- the element with coefficients g 0, ..., g (d-1) -/
noncomputable def ofCo (g : ℕ → ℤ) : R d := AdjoinRoot.mk _ (∑ u ∈ range d, monomial u (g u))

theorem co_add (a b : R d) (u : ℕ) : co (a + b) u = co a u + co b u := by simp [co]
theorem co_sub (a b : R d) (u : ℕ) : co (a - b) u = co a u - co b u := by simp [co]
theorem co_zsmul (n : ℤ) (a : R d) (u : ℕ) : co (n • a) u = n * co a u := by
  rw [co, map_smul]; simp [co]

theorem degree_poly : (X ^ d + 1 : ℤ[X]).degree = d := degree_X_pow_add_C (NeZero.pos d) 1

theorem degree_rem (a : R d) : (AdjoinRoot.modByMonicHom (monic d) a).degree < d := by
  induction a using AdjoinRoot.induction_on with
  | ih p => rw [AdjoinRoot.modByMonicHom_mk, ← degree_poly]; exact degree_modByMonic_lt p (monic d)

theorem degree_sum (g : ℕ → ℤ) : (∑ u ∈ range d, monomial u (g u) : ℤ[X]).degree < d := by
  refine (degree_sum_le _ _).trans_lt ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
    fun u hu => (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hu))

theorem co_ofCo (g : ℕ → ℤ) {u : ℕ} (hu : u < d) : co (ofCo g : R d) u = g u := by
  rw [co, ofCo, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (monic d)).mpr (by rw [degree_poly]; exact degree_sum g)]
  simp [coeff_monomial, hu]

theorem ofCo_co (a : R d) : ofCo (co a) = a := by
  have : (∑ u ∈ range d, monomial u (co a u) : ℤ[X]) = AdjoinRoot.modByMonicHom (monic d) a := by
    ext u
    by_cases hu : u < d
    · simp [coeff_monomial, hu, co]
    · rw [coeff_eq_zero_of_degree_lt ((degree_sum _).trans_le (by exact_mod_cast not_lt.mp hu)),
        coeff_eq_zero_of_degree_lt ((degree_rem a).trans_le (by exact_mod_cast not_lt.mp hu))]
  rw [ofCo, this]; exact AdjoinRoot.mk_leftInverse (monic d) a

theorem ext_co {a b : R d} (h : ∀ u < d, co a u = co b u) : a = b := by
  rw [← ofCo_co a, ← ofCo_co b, ofCo, ofCo]
  exact congrArg _ (sum_congr rfl fun u hu => by rw [h u (mem_range.mp hu)])

/-- the angle of the t-th root -/
noncomputable def ang (d t : ℕ) : ℝ := Real.pi * (2 * t + 1) / d
noncomputable def root (d t : ℕ) : ℂ := Complex.exp (ang d t * Complex.I)

theorem root_pow (t u : ℕ) : root d t ^ u = Complex.exp ((u * ang d t : ℝ) * Complex.I) := by
  rw [root, ← Complex.exp_nat_mul]; push_cast; ring_nf

theorem d_ang (t : ℕ) : d * ang d t = t * (2 * Real.pi) + Real.pi := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold ang; field_simp

theorem root_pow_d (t : ℕ) : root d t ^ d = -1 := by
  rw [root_pow, d_ang]; push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_assoc, Complex.exp_nat_mul_two_pi_mul_I]; simp

/-- the value at the t-th root -/
noncomputable def ev (t : ℕ) : R d →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) (root d t) (by simp [root_pow_d])

theorem ev_eq (t : ℕ) (a : R d) : ev t a = ∑ u ∈ range d, (co a u : ℂ) * root d t ^ u := by
  conv_lhs => rw [← ofCo_co a, ofCo, ev, AdjoinRoot.lift_mk]
  simp [eval₂_finset_sum, eval₂_monomial]

theorem conj_root (t : ℕ) : (starRingEnd ℂ) (root d t) * root d t = 1 := by
  rw [root, ← Complex.exp_conj, ← Complex.exp_add]; simp

/-- a(x) ↦ a(1/x) -/
noncomputable def star' : R d →+* R d :=
  AdjoinRoot.lift (Int.castRingHom _) (-(AdjoinRoot.root _) ^ (d - 1)) (by
    have h : (AdjoinRoot.root (X ^ d + 1 : ℤ[X])) ^ d = -1 := by
      have := AdjoinRoot.eval₂_root (X ^ d + 1 : ℤ[X])
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
      exact eq_neg_of_add_eq_zero_left this
    have e : (-(AdjoinRoot.root (X ^ d + 1 : ℤ[X])) ^ (d - 1)) ^ d = -1 := by
      rw [neg_pow, ← pow_mul, mul_comm (d - 1), pow_mul, h, ← pow_add]
      have := NeZero.pos d
      exact Odd.neg_one_pow ⟨d - 1, by omega⟩
    simp [e])

theorem ev_star (t : ℕ) (a : R d) : ev t (star' a) = (starRingEnd ℂ) (ev t a) := by
  have : (ev t).comp (star' (d := d)) = (starRingEnd ℂ).comp (ev t) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) ?_
    have h : root d t ^ (d - 1) * root d t = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos d), root_pow_d]
    have c := conj_root (d := d) t
    simp only [RingHom.comp_apply, star', ev, AdjoinRoot.lift_root, map_neg, map_pow]
    linear_combination (-(starRingEnd ℂ) (root d t)) * h + root d t ^ (d - 1) * c
  exact RingHom.congr_fun this a

theorem orth {u v : ℕ} (hu : u < d) (hv : v < d) :
    ∑ t ∈ range d, root d t ^ u * (starRingEnd ℂ) (root d t) ^ v = if u = v then (d : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp only [← mul_pow, mul_comm (root d _), conj_root]; simp
  · have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    set w := Complex.exp (2 * Real.pi * Complex.I / d) ^ ((u : ℤ) - v) with hw
    have hp := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
    have w1 : w ≠ 1 := by
      rw [hw, Ne, hp.zpow_eq_one_iff_dvd]
      intro hh
      have := Int.eq_zero_of_abs_lt_dvd hh (by rw [abs_lt]; constructor <;> omega)
      omega
    have wd : w ^ d = 1 := by
      rw [hw, ← zpow_natCast, ← zpow_mul, mul_comm ((u : ℤ) - v), zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
    have e : ∀ t : ℕ, root d t ^ u * (starRingEnd ℂ) (root d t) ^ v
        = Complex.exp ((u - v) * (Real.pi * Complex.I / d)) * w ^ t := fun t => by
      rw [hw, root, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ang]; push_cast; field_simp; ring
    simp only [e, ← mul_sum]
    rw [geom_sum_eq w1, wd]; simp

/-- Fourier inversion -/
theorem inversion (a : R d) {v : ℕ} (hv : v < d) :
    ∑ t ∈ range d, ev t a * (starRingEnd ℂ) (root d t) ^ v = d * (co a v : ℂ) := by
  simp only [ev_eq, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun u hu => by rw [orth (mem_range.mp hu) hv]]
  simp [hv, mul_comm]

/-- Parseval's identity -/
theorem parseval (a : R d) : ∑ t ∈ range d, ‖ev t a‖ ^ 2 = d * ∑ u ∈ range d, (co a u : ℝ) ^ 2 := by
  have : ∑ t ∈ range d, ev t a * (starRingEnd ℂ) (ev t a) = d * ∑ u ∈ range d, (co a u : ℂ) ^ 2 := by
    have e : ∀ t, ev t a * (starRingEnd ℂ) (ev t a)
        = ∑ v ∈ range d, (co a v : ℂ) * (ev t a * (starRingEnd ℂ) (root d t) ^ v) := fun t => by
      conv_lhs => rw [ev_eq t a, map_sum, ← ev_eq t a, mul_sum]
      exact sum_congr rfl fun v _ => by simp; ring
    simp only [e]
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun v hv => by rw [← mul_sum, inversion a (mem_range.mp hv)]; ring
  simp only [Complex.mul_conj'] at this
  exact_mod_cast this

variable {I : Type*} [Fintype I]

/-- squared Euclidean length of the coefficient vector -/
noncomputable def nsq (x : I → R d) : ℝ := ∑ i, ∑ u ∈ range d, (co (x i) u : ℝ) ^ 2

/-- sum of |x_i(zeta)|^2 at the t-th root -/
noncomputable def pow2 (x : I → R d) (t : ℕ) : ℝ := ∑ i, ‖ev t (x i)‖ ^ 2

theorem nsq_smul_le (c : R d) (x : I → R d) (S : ℝ) (h : ∀ t < d, pow2 x t ≤ S) :
    nsq (c • x) ≤ (∑ u ∈ range d, (co c u : ℝ) ^ 2) * S := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine le_of_mul_le_mul_left ?_ hd
  rw [nsq, mul_sum, ← mul_assoc, ← parseval, sum_mul]
  simp only [← parseval]
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h t (mem_range.mp ht)) (by positivity)

/-- g = sum of r_i r_i^* -/
noncomputable def auto (x : I → R d) : R d := ∑ i, x i * star' (x i)

theorem ev_auto (x : I → R d) (t : ℕ) : ev t (auto x) = (pow2 x t : ℝ) := by
  simp only [auto, map_sum, map_mul, ev_star, Complex.mul_conj', pow2]; push_cast; rfl

theorem pow2_eq (x : I → R d) (t : ℕ) :
    pow2 x t = ∑ u ∈ range d, (co (auto x) u : ℝ) * Real.cos (u * ang d t) := by
  have := congrArg Complex.re ((ev_auto x t).symm.trans (ev_eq t _))
  rw [Complex.ofReal_re, Complex.re_sum] at this
  rw [this]
  refine sum_congr rfl fun u _ => ?_
  rw [root_pow, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem co_auto (x : I → R d) {u : ℕ} (hu : u < d) :
    d * (co (auto x) u : ℝ) = ∑ t ∈ range d, pow2 x t * Real.cos (u * ang d t) := by
  have := congrArg Complex.re (inversion (auto x) hu).symm
  rw [Complex.re_sum, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re] at this
  rw [this]
  refine sum_congr rfl fun t _ => ?_
  rw [ev_auto, Complex.re_ofReal_mul, ← map_pow, Complex.conj_re, root_pow, Complex.exp_ofReal_mul_I_re]

theorem cos_flip {u : ℕ} (hu : u ≤ d) (t : ℕ) :
    Real.cos ((d - u : ℕ) * ang d t) = -Real.cos (u * ang d t) := by
  rw [Nat.cast_sub hu, sub_mul, d_ang, add_sub_assoc, add_comm, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]

theorem auto_flip (x : I → R d) {u : ℕ} (h0 : 0 < u) (hu : u < d) :
    (co (auto x) (d - u) : ℝ) = -co (auto x) u := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine mul_left_cancel₀ hd ?_
  rw [mul_neg, co_auto x hu, co_auto x (by omega), ← sum_neg_distrib]
  exact sum_congr rfl fun t _ => by rw [cos_flip hu.le, mul_neg]

theorem pow2_nonneg (x : I → R d) (t : ℕ) : 0 ≤ pow2 x t := sum_nonneg fun _ _ => by positivity

theorem auto_abs (x : I → R d) {u : ℕ} (hu : u < d) : |(co (auto x) u : ℝ)| ≤ co (auto x) 0 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine le_of_mul_le_mul_left ?_ hd
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, co_auto x hu, co_auto x (NeZero.pos d)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow2_nonneg x t)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow2_nonneg x t)

/-- g_0 is the squared length -/
theorem auto_zero (x : I → R d) : (co (auto x) 0 : ℝ) = nsq x := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine mul_left_cancel₀ hd ?_
  rw [co_auto x (NeZero.pos d), nsq, mul_sum]
  simp only [← parseval, pow2, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  exact sum_comm

/-- the table of rounded cosines -/
noncomputable def cosTab (d a u : ℕ) : ℤ := round (2 ^ 16 * Real.cos (u * ang d a))

/-- the randomizer test, for d = 2h -/
def ok (h : ℕ) (Bs : ℤ) (x : I → R d) : Prop :=
  ∀ a < h, (2 ^ 16 + h) * co (auto x) 0 + 2 * ∑ u ∈ Ico 1 h, co (auto x) u * cosTab d a u ≤ 2 ^ 16 * Bs ^ 2

theorem pow2_half {h : ℕ} (hd : d = 2 * h) (x : I → R d) (t : ℕ) :
    pow2 x t = co (auto x) 0 + 2 * ∑ u ∈ Ico 1 h, (co (auto x) u : ℝ) * Real.cos (u * ang d t) := by
  have h0 : 0 < h := by have := NeZero.pos d; omega
  set F : ℕ → ℝ := fun u => (co (auto x) u : ℝ) * Real.cos (u * ang d t) with hF
  have mid : (co (auto x) h : ℝ) = 0 := by
    have := auto_flip x h0 (by omega : h < d)
    rw [show d - h = h by omega] at this; linarith
  have refl : ∑ u ∈ Ico (h + 1) d, F u = ∑ u ∈ Ico 1 h, F u := by
    refine sum_bij' (fun u _ => d - u) (fun u _ => d - u) ?_ ?_ ?_ ?_ ?_
    all_goals intro u hu; rw [mem_Ico] at hu
    · rw [mem_Ico]; omega
    · rw [mem_Ico]; omega
    · show d - (d - u) = u; omega
    · show d - (d - u) = u; omega
    · simp only [hF]; rw [auto_flip x (by omega) hu.2, cos_flip hu.2.le]; ring
  rw [pow2_eq, range_eq_Ico, ← sum_Ico_consecutive F (Nat.zero_le 1) (by omega : 1 ≤ d),
    ← sum_Ico_consecutive F (by omega : 1 ≤ h) (by omega : h ≤ d),
    ← sum_Ico_consecutive F (Nat.le_succ h) (by omega : h + 1 ≤ d), refl]
  simp [hF, mid]; ring

/-- Lemma 1(a): the test certifies the spectral norm. -/
theorem spec_le {h : ℕ} (hd : d = 2 * h) {Bs : ℤ} {x : I → R d} (hx : ok h Bs x) :
    ∀ t < d, pow2 x t ≤ (Bs : ℝ) ^ 2 := by
  have h0 : 0 < h := by have := NeZero.pos d; omega
  have low : ∀ a < h, pow2 x a ≤ (Bs : ℝ) ^ 2 := fun a ha => by
    have k : ((2 : ℝ) ^ 16 + h) * co (auto x) 0
        + 2 * ∑ u ∈ Ico 1 h, (co (auto x) u : ℝ) * cosTab d a u ≤ 2 ^ 16 * (Bs : ℝ) ^ 2 := by
      exact_mod_cast hx a ha
    have g0 : (0 : ℝ) ≤ co (auto x) 0 := (abs_nonneg _).trans (auto_abs x (NeZero.pos d))
    have e : ∑ u ∈ Ico 1 h, 2 ^ 16 * ((co (auto x) u : ℝ) * Real.cos (u * ang d a))
        ≤ ∑ u ∈ Ico 1 h, ((co (auto x) u : ℝ) * cosTab d a u + co (auto x) 0 * (1 / 2)) :=
      sum_le_sum fun u hu => by
        have b := mul_le_mul (auto_abs x (by rw [mem_Ico] at hu; omega : u < d))
          (abs_sub_round (2 ^ 16 * Real.cos (u * ang d a))) (abs_nonneg _) g0
        rw [← abs_mul] at b
        have := (le_abs_self _).trans b
        unfold cosTab; linarith
    rw [sum_add_distrib, sum_const, Nat.card_Ico, ← mul_sum, nsmul_eq_mul, Nat.cast_sub h0] at e
    rw [pow2_half hd]
    push_cast at e
    nlinarith
  intro t ht
  by_cases hh : t < h
  · exact low t hh
  · have : pow2 x t = pow2 x (d - 1 - t) := by
      rw [pow2_eq, pow2_eq]
      refine sum_congr rfl fun u _ => ?_
      have dz : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have : (u : ℝ) * ang d (d - 1 - t) = u * (2 * Real.pi) - u * ang d t := by
        unfold ang
        rw [Nat.cast_sub (by omega), Nat.cast_sub (NeZero.pos d)]; push_cast; field_simp; ring
      rw [this, Real.cos_nat_mul_two_pi_sub]
    rw [this]; exact low _ (by omega)

/-- A randomizer that passes the test is short. -/
theorem ok_short {h : ℕ} (hd : d = 2 * h) {Bs : ℤ} {x : I → R d} (hx : ok h Bs x) : nsq x ≤ (Bs : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine le_of_mul_le_mul_left ?_ hp
  rw [← auto_zero, co_auto x (NeZero.pos d)]
  refine (sum_le_sum fun t ht => ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
  simpa using spec_le hd hx t (mem_range.mp ht)

end ListRejectionSig.Shift.Concrete
