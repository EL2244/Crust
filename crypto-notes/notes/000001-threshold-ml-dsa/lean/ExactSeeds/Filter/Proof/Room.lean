import ExactSeeds.Filter.Proof.Certs
/-! # From a certificate to the weights, the variance and the premise `Room` of `RandomTypical` -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof Real
open scoped BigOperators
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall

/-- Bounds for the key test: `lo ≤ exp t ≤ hi`, the weights and `s ≤ σ`. -/
structure KeyCert where (t υ lo hi s : ℚ) (ws : List ℕ)
def KeyCert.Ok (c : KeyCert) : Prop :=
  0 ≤ c.t ∧ c.t ≤ 1 ∧ 0 < c.υ ∧ 0 < c.lo ∧ c.lo ≤ expLo c.t ∧ expHi c.t ≤ c.hi ∧ c.υ ^ 2 * c.hi ^ 4 ≤ 1 ∧ 0 < c.s ∧ 7 ≤ c.s ^ 2 ∧
  c.s ^ 2 ≤ 256 * (c.υ / (1 + c.υ) * (1 - c.υ / (1 + c.υ))) ∧ c.ws.length = 5 ∧
  ∀ v < 5, 1 ≤ c.ws.getD v 0 ∧ 2 ^ (c.ws.getD v 0 - 1) < (1 + c.υ * ((c.lo ^ v + (c.hi ^ v)⁻¹) / 2)) ^ 1024 ∧
    (1 + c.υ * ((c.hi ^ v + (c.lo ^ v)⁻¹) / 2)) ^ 1024 ≤ 2 ^ c.ws.getD v 0
instance (c : KeyCert) : Decidable c.Ok := by unfold KeyCert.Ok; infer_instance
structure KeyCert.Holds (c : KeyCert) (ρ : Row) : Prop where
  (υ : 0 < ρ.υ) (lo : ∀ e : ℕ, (c.lo : ℝ) ^ e ≤ 2 * cosh (ρ.t * e)) (lo0 : (0 : ℝ) < c.lo) (s0 : (0 : ℝ) < c.s) (seven : 7 ≤ ρ.variance)
  (s : c.s ≤ √ρ.variance) (weights : (List.range 5).map ρ.weight = c.ws)
theorem ceil_logb {u : ℝ} {w : ℕ} (hu : 0 < u) (h0 : 1 ≤ w) (h1 : 2 ^ (w - 1) < u ^ 1024) (h2 : u ^ 1024 ≤ 2 ^ w) : ⌈1024 * logb 2 u⌉₊ = w := by
  have e : 1024 * logb 2 u = logb 2 (u ^ 1024) := by rw [logb_pow]; rfl
  rw [e, Nat.ceil_eq_iff (by omega), lt_logb_iff_rpow_lt one_lt_two (pow_pos hu _), logb_le_iff_le_rpow one_lt_two (pow_pos hu _), rpow_natCast,
    rpow_natCast]
  exact ⟨h1, h2⟩
theorem variance_step {υ u : ℝ} (h0 : 0 < υ) (h1 : υ ≤ u) (h2 : υ * u ≤ 1) : υ / (1 + υ) * (1 - υ / (1 + υ)) ≤ u / (1 + u) * (1 - u / (1 + u)) := by
  have a : 0 < 1 + υ := by linarith
  have b : 0 < 1 + u := by linarith
  rw [show υ / (1 + υ) * (1 - υ / (1 + υ)) = υ / (1 + υ) ^ 2 by field_simp; ring, show u / (1 + u) * (1 - u / (1 + u)) = u / (1 + u) ^ 2 by
    field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
theorem KeyCert.holds {c : KeyCert} (h : c.Ok) {ρ : Row} (ht : ρ.t = c.t) (hυ : ρ.υ = c.υ) : c.Holds ρ := by
  obtain ⟨t0, t1, υ0, l0, l1, h1, sq, s0, s7, sv, len, ws⟩ := h
  have lo : (c.lo : ℝ) ≤ exp c.t := (Rat.cast_le.2 l1).trans (expLo_le t0)
  have hi : exp c.t ≤ (c.hi : ℝ) := (le_expHi t0 t1).trans (Rat.cast_le.2 h1)
  have l0' : (0 : ℝ) < c.lo := by exact_mod_cast l0
  have υ0' : (0 : ℝ) < c.υ := by exact_mod_cast υ0
  have a (v : ℕ) : (c.lo : ℝ) ^ v ≤ exp (c.t * v) := by rw [mul_comm, exp_nat_mul]; exact pow_le_pow_left₀ l0'.le lo v
  have b (v : ℕ) : exp (c.t * v) ≤ (c.hi : ℝ) ^ v := by rw [mul_comm, exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le hi v
  have var : (256 * (c.υ / (1 + c.υ) * (1 - c.υ / (1 + c.υ))) : ℝ) ≤ ρ.variance := by
    refine mul_le_mul_of_nonneg_left (le_inf' _ _ fun v hv => ?_) (by norm_num)
    rw [Row.p, ht, hυ]
    refine variance_step υ0' (le_mul_of_one_le_right υ0'.le (one_le_cosh _)) ?_
    have t0' : (0 : ℝ) ≤ c.t := by exact_mod_cast t0
    have : cosh (c.t * v) ≤ (c.hi : ℝ) ^ 4 := by
      refine le_trans ?_ ((exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_of_lt_succ (mem_range.1 hv))) t0')).trans (b 4))
      have := exp_le_exp.2 (neg_le_self (show (0 : ℝ) ≤ c.t * v by positivity))
      rw [cosh_eq]; linarith
    have sq' : (c.υ : ℝ) ^ 2 * c.hi ^ 4 ≤ 1 := by exact_mod_cast sq
    rw [← mul_assoc, ← pow_two]
    exact (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans sq'
  have sv' : (c.s : ℝ) ^ 2 ≤ ρ.variance := le_trans (by exact_mod_cast sv) var
  refine ⟨hυ ▸ υ0', fun e => ?_, l0', by exact_mod_cast s0, le_trans (by exact_mod_cast s7) sv', le_sqrt_of_sq_le sv', ?_⟩
  · have := exp_pos (-(c.t * e : ℝ))
    rw [ht, cosh_eq]; linarith [a e]
  · refine List.ext_getElem (by simp [len]) fun v h _ => ?_
    have hv : v < 5 := by simpa using h
    obtain ⟨w0, w1, w2⟩ := ws v hv
    rw [List.getElem_map, List.getElem_range, List.getElem_eq_getD 0, Row.weight, ht, hυ]
    have hi0 : (0 : ℝ) < c.hi := (exp_pos _).trans_le hi
    have c1 : ((c.lo : ℝ) ^ v + ((c.hi : ℝ) ^ v)⁻¹) / 2 ≤ cosh (c.t * v) := by
      rw [cosh_eq, exp_neg]
      exact div_le_div_of_nonneg_right (add_le_add (a v) (inv_anti₀ (exp_pos _) (b v))) zero_le_two
    have c2 : cosh (c.t * v) ≤ ((c.hi : ℝ) ^ v + ((c.lo : ℝ) ^ v)⁻¹) / 2 := by
      rw [cosh_eq, exp_neg]
      exact div_le_div_of_nonneg_right (add_le_add (b v) (inv_anti₀ (by positivity) (a v))) zero_le_two
    refine ceil_logb (by positivity) w0 (lt_of_lt_of_le (by exact_mod_cast w1)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left c1 υ0'.le) _) _))
      ((pow_le_pow_left₀ (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left c2 υ0'.le) _) _).trans (by exact_mod_cast w2))

/-- Bounds on the exponentials of the two rates, the three peaks, `2^(cap/1024)` and the printed figures `2^(-nd/10)` and `2^(-nl/10)`. -/
structure TailCert where (rate : RateCert) (key : KeyCert) (cap nd nl : ℕ) (Ew Ey Ax Aw Ay P Td Tl : ℚ)
def TailCert.Ok (c : TailCert) : Prop :=
  let d : ℚ := 1 - 1 / 10 ^ 9
  let rw : ℚ := 1536 * (256 * c.rate.a' / (1 - c.rate.a') / (523383 * d))
  let ry : ℚ := 1280 * (256 * c.rate.b' / (1 - c.rate.b') / (1048183 * d))
  let B : ℚ := c.P * (c.key.υ ^ 49)⁻¹ * ((Nat.descFactorial 256 49 / Nat.factorial 49 : ℕ) : ℚ)⁻¹ * (0.4689 / c.key.s)
  0 ≤ rw ∧ rw ≤ 1 ∧ expHi rw ≤ c.Ew ∧ 0 ≤ ry ∧ ry ≤ 1 ∧ expHi ry ≤ c.Ey ∧ 1 ≤ c.Ew ∧ 1 ≤ c.Ey ∧ 0 ≤ c.P ∧ 2 ^ c.cap ≤ c.P ^ 1024 ∧
  0 ≤ c.Td ∧ c.Td ^ 10 * 2 ^ c.nd ≤ 1 ∧ 0 ≤ c.Tl ∧ c.Tl ^ 10 * 2 ^ c.nl ≤ 1 ∧
  (∀ e < 197, (xn c.rate.r (e : ℕ) + xn c.rate.r (-(e : ℕ)) : ℚ) ≤ c.Ax * c.key.lo ^ e ∧
    c.Ew ^ xn c.rate.r (e : ℕ) - 1 + (c.Ew ^ xn c.rate.r (-(e : ℕ)) - 1) ≤ c.Aw * c.key.lo ^ e ∧
    c.Ey ^ xn c.rate.r (-(e : ℕ)) - 1 + (c.Ey ^ xn c.rate.r (e : ℕ) - 1) ≤ c.Ay * c.key.lo ^ e) ∧
  (if c.rate.both then (1 - c.rate.a) * (c.Aw * B) else 0) + c.rate.a' * (1 - c.rate.b) * (c.Ay * B) ≤ 256 * c.Tl / 1.01 ∧
  (if c.rate.both then 1536 * (c.Ax * B) / (523383 * d) else 0) + 1280 * (c.Ax * B) / (1048183 * d) ≤ c.Td / 1.01 ∧
  c.Ew ^ c.rate.r + c.Ey ^ c.rate.r ≤ 2 ^ 103 * (256 * c.Tl / 1.01) ∧ 2 ≤ 2 ^ 103 * (c.Td / 1.01)
instance (c : TailCert) : Decidable c.Ok := by unfold TailCert.Ok; infer_instance

theorem le_figure {T : ℝ} {n : ℕ} (h0 : 0 ≤ T) (h : T ^ 10 * 2 ^ n ≤ 1) : T ≤ 2 ^ (-(n / 10) : ℝ) := by
  refine (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : 10 ≠ 0)).1 ?_
  rw [← rpow_natCast (2 ^ _), ← rpow_mul zero_le_two, show -(n / 10 : ℝ) * (10 : ℕ) = -n by push_cast; ring, rpow_neg zero_le_two, rpow_natCast,
    ← one_div, le_div_iff₀ (by positivity)]
  exact h
theorem cap_le {P : ℝ} {n : ℕ} (h0 : 0 ≤ P) (h : 2 ^ n ≤ P ^ 1024) : (2 : ℝ) ^ ((n : ℝ) / 1024) ≤ P := by
  refine (pow_le_pow_iff_left₀ (by positivity) h0 (by norm_num : 1024 ≠ 0)).1 ?_
  rwa [← rpow_natCast (2 ^ _), ← rpow_mul zero_le_two, show (n / 1024 : ℝ) * (1024 : ℕ) = n by push_cast; ring, rpow_natCast]
/-- `OneCoefficient`, with rational bounds on its factors. -/
theorem mean_le_cert {c : KeyCert} {ρ : Row} (K : c.Holds ρ) {P A : ℝ} (hP : (2 : ℝ) ^ ((ρ.cap : ℝ) / 1024) ≤ P) {g : ℤ → ℝ} (g0 : ∀ e, 0 ≤ g e)
    (hA : ∀ e < 197, g (e : ℕ) + g (-(e : ℕ)) ≤ A * c.lo ^ e) {n : ℕ} {s : Vec n ℤ} (i : Fin (n * 256)) (hs : ρ.Meets s i.divNat) :
    𝔼 c ∈ Ball, g (scale c s i) ≤ A * (P * (ρ.υ ^ 49)⁻¹ * (Nat.choose 256 49 : ℝ)⁻¹ * (0.4689 / c.s)) := by
  have A0 : 0 ≤ A := by
    have := (add_nonneg (g0 _) (g0 _)).trans (hA 0 (by norm_num))
    rwa [pow_zero, mul_one] at this
  have pk : ρ.peak g ≤ A := sup'_le _ _ fun e he => by
    rw [div_le_iff₀ (by positivity)]
    exact (hA e (mem_range.1 he)).trans (mul_le_mul_of_nonneg_left (K.lo e) A0)
  refine (oneCoefficient ρ n s i g K.υ K.seven hs g0).trans ?_
  have := K.υ; have := K.s0
  rw [Row.bound, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  generalize (Nat.choose 256 49 : ℕ) = C
  have P0 : 0 ≤ P := le_trans (by positivity) hP
  gcongr
  exact K.s
/-- The exponential of a rate, bounded by the mean of powers over the places. -/
theorem exp_rate {n : ℕ} [NeZero n] (z : Fin n → ℕ) {a a' N δ E : ℝ} (a0 : 0 ≤ a) (ha : a ≤ a') (a1 : a' < 1) (N0 : 0 < N) (hδ : δ ≤ 1 / 10 ^ 9)
    (hE : exp (n * (256 * a' / (1 - a') / (N * (1 - 1 / 10 ^ 9)))) ≤ E) :
    exp (256 * a * ((∑ i, (z i : ℝ)) / (N * (1 - δ))) / (1 - a)) - 1 ≤ 𝔼 i, (E ^ z i - 1) := by
  rw [expect_sub_distrib, expect_const univ_nonempty]
  refine sub_le_sub_right (le_trans (exp_le_exp.2 ?_) (exp_sum_le z (by rw [Fintype.card_fin]; exact hE))) _
  have S0 : 0 ≤ ∑ i, (z i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have : 0 < 1 - a' := by linarith
  have : 0 ≤ a' := a0.trans ha
  rw [show 256 * a * ((∑ i, (z i : ℝ)) / (N * (1 - δ))) / (1 - a) = 256 * a / (1 - a) / (N * (1 - δ)) * ∑ i, (z i : ℝ) by ring]
  gcongr
theorem phi_nonneg {σ : Slots} {ρ : Row} (hδ : σ.delta < 1) (a0 : 0 ≤ aW σ ρ) (a1 : aW σ ρ < 1) (b0 : 0 ≤ aY σ ρ) (b1 : aY σ ρ < 1) (s : Pair) (c : Chal) :
    0 ≤ Phi σ ρ s c := by
  exact add_nonneg (mul_nonneg (sub_pos.2 a1).le (sub_nonneg.2 (one_le_exp
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) a0) (XW_nonneg hδ ρ s c)) (sub_pos.2 a1).le))))
    (mul_nonneg (mul_nonneg a0 (sub_pos.2 b1).le) (sub_nonneg.2 (one_le_exp
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) b0) (XY_nonneg hδ ρ s c)) (sub_pos.2 b1).le))))

theorem TailCert.room {c : TailCert} (h : c.Ok) {ρ : Row} (R : c.rate.Holds ρ) (K : c.key.Holds ρ) (hr : ρ.r = c.rate.r) (r1 : ρ.r ≤ 196)
    (hb : ρ.both = c.rate.both) (hυ : ρ.υ = c.key.υ) (hc : ρ.cap = c.cap) : Room design ρ (2 ^ (-(c.nl / 10) : ℝ)) (2 ^ (-(c.nd / 10) : ℝ)) := by
  obtain ⟨w0, w1, w2, y0, y1, y2, h⟩ := h
  have Ew := (le_expHi w0 w1).trans (Rat.cast_le.2 w2)
  have Ey := (le_expHi y0 y1).trans (Rat.cast_le.2 y2)
  rw [← Nat.choose_eq_descFactorial_div_factorial] at h
  simp only [← Rat.cast_le (K := ℝ), apply_ite ((↑) : ℚ → ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_inv,
    Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero, Rat.cast_natCast, Rat.cast_ofScientific, ← hr, ← hb, ← hυ, ← hc] at h Ew Ey
  obtain ⟨e1, e2, P0, P1, d0, d1, l0, l1, pk, fl, fd, ml, md⟩ := h
  have Tl := le_figure l0 l1
  have Td := le_figure d0 d1
  have hP := cap_le P0 P1
  clear P1 d1 l1 w0 w1 w2 y0 y1 y2
  generalize (2 : ℝ) ^ (-(c.nl / 10) : ℝ) = Λ at Tl ⊢
  generalize (2 : ℝ) ^ (-(c.nd / 10) : ℝ) = δ' at Td ⊢
  have dl : design.delta < 1 := delta_small.trans_lt (by norm_num)
  have a0 := (R.a0.trans_le R.a).le
  have a1 := R.a'.trans_lt R.a1
  have b0 := (R.b0.trans_le R.b).le
  have b1 := R.b'.trans_lt R.b1
  have phi (s : Pair) (k : Chal) : Phi design ρ s k ≤ (if ρ.both then (1 - c.rate.a) * 𝔼 i, ((c.Ew : ℝ) ^ xn ρ.r (scale k s.2 i) - 1) else 0) +
      c.rate.a' * (1 - c.rate.b) * 𝔼 i, ((c.Ey : ℝ) ^ xn ρ.r (-scale k s.1 i) - 1) := by
    refine add_le_add ?_ (mul_le_mul (mul_le_mul R.a' (sub_le_sub_left R.b _) (sub_pos.2 b1).le (a0.trans R.a')) ?_
      (sub_nonneg.2 (one_le_exp (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) b0) (XY_nonneg dl _ _ _)) (sub_pos.2 b1).le)))
      (mul_nonneg (a0.trans R.a') (sub_pos.2 (R.b.trans_lt b1)).le))
    · rw [XW]
      split_ifs
      · have := exp_rate (fun i => xn ρ.r (scale k s.2 i)) a0 R.a' R.a1 (N := 523383) (E := c.Ew) (by norm_num) delta_small
          (by rw [show ((6 * 256 : ℕ) : ℝ) = 1536 by norm_num]; exact Ew)
        simp only [xn_cast, ← Int.cast_sum] at this
        exact mul_le_mul (sub_le_sub_left R.a _) this (sub_nonneg.2 (one_le_exp (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) a0)
          (div_nonneg (Int.cast_nonneg (sum_nonneg fun _ _ => x_nonneg _ _)) (by linarith only [dl]))) (sub_pos.2 a1).le))) (sub_pos.2 (R.a.trans_lt a1)).le
      · simp
    · have := exp_rate (fun i => xn ρ.r (-scale k s.1 i)) b0 R.b' R.b1 (N := 1048183) (E := c.Ey) (by norm_num) delta_small
        (by rw [show ((5 * 256 : ℕ) : ℝ) = 1280 by norm_num]; exact Ey)
      simp only [xn_cast, ← Int.cast_sum] at this
      exact this
  have den (N : ℝ) (N0 : 0 < N) {z z' : ℝ} (z0 : 0 ≤ z') (hz : z ≤ z') : z / (N * (1 - design.delta)) ≤ z' / (N * (1 - 1 / 10 ^ 9)) :=
    div_le_div₀ z0 hz (mul_pos N0 (by norm_num)) (mul_le_mul_of_nonneg_left (sub_le_sub_left delta_small _) N0.le)
  intro s hs
  have mx {n : ℕ} {v : Vec n ℤ} (g : ℤ → ℤ) (hg : ∀ e, xn ρ.r (g e) + xn ρ.r (g (-e)) = xn ρ.r e + xn ρ.r (-e)) (hv : ∀ j, ρ.Meets v j) :=
    fun i => mean_le_cert K hP (g := fun e => xn ρ.r (g e)) (fun _ => Nat.cast_nonneg _) (fun e he => by
      rw [← Nat.cast_add, hg, Nat.cast_add]; exact (pk e he).1) i (hv _)
  generalize hB : (c.P : ℝ) * (ρ.υ ^ 49)⁻¹ * (Nat.choose 256 49 : ℝ)⁻¹ * (0.4689 / c.key.s) = B at fl fd mx
  refine ⟨(expect_le_expect fun k _ => phi s k).trans (le_trans ?_ (fl.trans (by gcongr))), le_trans ?_ (fd.trans (by gcongr)), fun o =>
    ⟨phi_nonneg dl a0 a1 b0 b1 _ _, (phi s _).trans (le_trans ?_ (ml.trans (by gcongr))), le_trans ?_ (md.trans (by gcongr))⟩⟩
  · rw [expect_add_distrib, ← mul_expect, expect_comm]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => hB ▸ mean_le_cert K hP
      (g := fun e => (c.Ey : ℝ) ^ xn ρ.r (-e) - 1) (fun _ => sub_nonneg.2 (one_le_pow₀ e2)) (fun e he => by
        rw [neg_neg]; exact (pk e he).2.2) i (hs.1 _)) (mul_nonneg (a0.trans R.a') (sub_pos.2 (R.b.trans_lt b1)).le))
    split_ifs with bb
    · rw [← mul_expect, expect_comm]
      exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => hB ▸ mean_le_cert K hP (g := fun e => (c.Ew : ℝ) ^ xn ρ.r e - 1)
        (fun _ => sub_nonneg.2 (one_le_pow₀ e1)) (fun e he => (pk e he).2.1) i (hs.2.2 bb _)) (sub_pos.2 (R.a.trans_lt a1)).le
    · simp
  · have my := mx Neg.neg (fun e => by rw [neg_neg, add_comm]) hs.1
    have B0 : 0 ≤ c.Ax * B := (expect_nonneg fun _ _ => Nat.cast_nonneg _).trans (my 0)
    rw [expect_add_distrib]
    refine add_le_add ?_ ?_
    · simp only [XW]
      split_ifs with bb
      · simp only [Int.cast_sum, ← xn_cast]
        rw [← expect_div, expect_sum_comm]
        refine den _ (by norm_num) (mul_nonneg (by norm_num) B0) ((sum_le_card_nsmul _ _ _ fun i _ => mx id (fun _ => rfl) (hs.2.2 bb) i).trans_eq ?_)
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      · simp
    · simp only [XY, Int.cast_sum, ← xn_cast]
      rw [← expect_div, expect_sum_comm]
      refine den _ (by norm_num) (mul_nonneg (by norm_num) B0) ((sum_le_card_nsmul _ _ _ fun i _ => my i).trans_eq ?_)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  · have top {E : ℝ} (hE : 1 ≤ E) {e : ℤ} (he : |e| ≤ 196) : E ^ xn ρ.r e - 1 ≤ E ^ ρ.r :=
      (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ hE (Int.toNat_le.2 (x_le r1 he)))
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => top e2 (by
      rw [abs_neg]; exact abs_shift o (passes_short hs).1 i)) (mul_nonneg (a0.trans R.a') (sub_pos.2 (R.b.trans_lt b1)).le)).trans
      (mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans e2) _) (mul_le_one₀ R.a1.le (sub_pos.2 (R.b.trans_lt b1)).le (sub_le_self _ R.b0.le))))
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => top e1 (abs_shift o (passes_short hs).2 i))
        (sub_pos.2 (R.a.trans_lt a1)).le).trans (mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans e1) _) (sub_le_self _ R.a0.le))
    · exact pow_nonneg (zero_le_one.trans e1) _
  · have one {n : ℕ} (z : Fin n → ℤ) (hz : ∀ i, |z i| ≤ 196) (hn : n ≤ 1536) {N : ℝ} (hN : 523383 ≤ N) :
        (∑ i, x ρ.r (z i) : ℤ) / (N * (1 - design.delta)) ≤ 1 := by
      have : ∑ i, x ρ.r (z i) ≤ 1536 * 196 := (sum_le_card_nsmul _ _ 196 fun i _ => (x_le r1 (hz i)).trans (by exact_mod_cast r1)).trans (by
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; omega)
      refine (den N (by linarith only [hN]) (by norm_num) (Int.cast_le.2 this)).trans ((div_le_one (by linarith only [hN])).2 ?_)
      push_cast; linarith only [hN]
    rw [← one_add_one_eq_two]
    refine add_le_add ?_ (one _ (fun i => by rw [abs_neg]; exact abs_shift o (passes_short hs).1 i) (by norm_num) (by norm_num))
    rw [XW]
    split_ifs
    exacts [one _ (abs_shift o (passes_short hs).2) (by norm_num) le_rfl, zero_le_one]
end ExactSeeds.Filter.Proof
