import RerandomisableKeys.GameProof
import RerandomisableKeys.ProgramFork
import RerandomisableKeys.SweepLaw
import RerandomisableKeys.NegacyclicParseval
/-! Extraction (forge_bound) and norms (an instance of Lin), the fork to a short kernel vector, simulation up to a factor, lines, Poisson, the octagon bound. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Finset
section
variable {Sg : Sig} {α ι : Type} [Fintype ι]
theorem fork_mono {R R' : Fin3 Sg α → Fin3 Sg α → Prop} (h : ∀ u u', u'.1 = u.1 → R u u' → R' u u') (B : Prog Sg α) :
    ∀ τ sn sn', (∀ u, sn u ≤ sn' u) → B.fork R τ sn ≤ B.fork R' τ sn' := by
  have s : ∀ B x τ sn sn', (∀ u, sn u ≤ sn' u) → ∀ u, snap R B x τ sn u ≤ snap R' B x τ sn' u := fun B x τ sn sn' l u => by
    unfold snap; split
    · next e => exact ex_mono (fun u' => ind_mono fun w => ⟨w.1, h _ _ (w.1.trans e.2.symm) w.2⟩) _ _
    · exact l u
  induction B with
  | ask x k ih => intro τ sn sn' l; simp only [Prog.fork, look]; split; exact ih _ _ _ _ (s _ _ _ _ _ l); exact avg_mono fun _ => ih _ _ _ _ (s _ _ _ _ _ l)
  | coin k ih => exact fun τ sn sn' l => avg_mono fun _ => avg_mono fun _ => ih _ _ _ _ _ l
  | out => intro τ sn sn' l; simp only [Prog.fork, look]; split; exact s _ _ _ _ _ l _; exact avg_mono fun _ => s _ _ _ _ _ l _
  | stop => exact fun _ _ _ _ => le_rfl
/-- (h - h', v - v') is a kernel vector of [-t0 | f] with h ≠ h', of length at most b (e = coordinates of (h, v)) -/
def Ker (e : Fin3 Sg (Sg.Wc × Sg.X) → ι → ℝ) (b : ℝ) (t0 : Sg.Y) (u u' : Fin3 Sg (Sg.Wc × Sg.X)) : Prop :=
  ∃ h h', Sg.sib u.2.2 u.2.1.1 = some h ∧ Sg.sib u'.2.2 u'.2.1.1 = some h' ∧ h ≠ h' ∧
    Sg.f (u.2.1.2 - u'.2.1.2) = Sg.cY h t0 - Sg.cY h' t0 ∧ ∑ i, (e u i - e u' i) ^ 2 ≤ b ^ 2
variable (par : Sg.C → Sg.Ct) (hp : ∀ c w h, Sg.sib c w = some h → par h = c) (hr : ∀ w w', Sg.wp w = Sg.wp w' → Sg.rep w = Sg.rep w')
  (e : Fin3 Sg (Sg.Wc × Sg.X) → ι → ℝ) {β : ℝ} (β0 : 0 < β) (hb : ∀ t0 u, ST t0 u.1 u.2.1 u.2.2 → ∑ i, e u i ^ 2 ≤ β ^ 2)
include hp hr β0 hb
theorem st_fork {Ω : Type} [Fintype Ω] [Nonempty Ω] (B : Ω → Sg.Y → Prog Sg (Sg.Wc × Sg.X)) {M} (M0 : 0 < M) (b : ∀ ω t, (B ω t).Le M) :
    avg (fun ω => gameST (B ω)) ≤ 17 * M / Fintype.card Sg.Ct +
      √(17 * M * avg fun ω : Ω × Sg.Y => (B ω.1 ω.2).fork (Ker e (1.458 * β) ω.2) (fun _ => none) 0) := by
  have := fork17 (e := e) (fun ω : Ω × Sg.Y => B ω.1 ω.2) (fun ω => ST ω.2) β0 M0 (fun ω => b _ _) fun ω => hb ω.2
  rw [avg_prod] at this
  refine this.trans (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (avg_mono fun ω =>
    fork_mono ?_ _ _ _ _ fun _ => le_rfl) (by positivity))) _)
  rintro u u' p ⟨⟨w, h, a, f, _⟩, ⟨w', h', a', f', _⟩, c, d⟩
  refine ⟨h, h', a, a', fun z => c ((hp _ _ _ a').symm.trans (z ▸ hp _ _ _ a)), ?_, d.trans (by nlinarith [sq_nonneg β])⟩
  rw [map_sub, eq_add_of_sub_eq f, eq_add_of_sub_eq f', hr _ _ (w.trans (p ▸ w'.symm))]; abel
/-- with marks (adaptive openings), classical, true coins: eSIS is the success of the rewinding solver -/
theorem forge_bound (n Q R q : ℕ) (A : (Fin n → Sg.Y) → Adv Sg n) (b : ∀ t, (A t).Le Q R q) (eSIS eKey : ℝ)
    (si : avg (fun ω : Tape Sg n q × Sg.Y => (solver A q ω.1 ω.2).fork (Ker e (1.458 * β) ω.2) (fun _ => none) 0) ≤ eSIS)
    (ky : ∀ k c, |advKey (test A q k c)| ≤ eKey) :
    gameT A ≤ Sg.γ ^ R * (Real.exp 1 * (q + 2) * (17 * (Q + R + 2 : ℕ) / Fintype.card Sg.Ct + √(17 * (Q + R + 2 : ℕ) * eSIS) +
      (1 + Fintype.card Sg.Rj) * R * (Q + R + 1) * Sg.p) + 2 * Real.exp 1 * n * eKey) :=
  tbound' Sg n Q R q A b _ _ ((st_fork par hp hr e β0 hb _ (Nat.succ_pos _) (tbound Sg n Q R q A b).1).trans
    (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left si (by positivity))) _)) ky
end

namespace ManyMessageSet
open NegacyclicNorm
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] (N : NegacyclicNorm.Neg d K) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- Euclidean length of the coefficients of a vector over R = Z[X]/(X^d + 1) -/
noncomputable def nv (x : ι → N.R) : ℝ := √(∑ p : ι × Fin d, N.b.repr (x p.1) p.2 ^ 2)
/-- spec(z) <= T: every complex place -/
def Spec (T : ℝ) (z : N.R) : Prop := ∀ v : K →ₐ[ℝ] ℂ, ‖v z‖ ≤ T
theorem nv_sq (x : ι → N.R) : nv N x ^ 2 = ∑ j, N.nrm (x j) ^ 2 := by
  rw [nv, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
  simp only [Neg.nrm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
theorem nv_nonneg (x : ι → N.R) : 0 ≤ nv N x := Real.sqrt_nonneg _
theorem nv_sub (x y : ι → N.R) : nv N (x - y) ≤ nv N x + nv N y := by
  have := norm_sub_le (WithLp.toLp 2 fun p : ι × Fin d => N.b.repr (x p.1) p.2) (WithLp.toLp 2 fun p : ι × Fin d => N.b.repr (y p.1) p.2)
  simpa [EuclideanSpace.norm_eq, nv] using this
theorem spec_mul {T z} (h : Spec N T z) (x : K) : N.nrm (z * x) ^ 2 ≤ T ^ 2 * N.nrm x ^ 2 ∧ N.nrm z ^ 2 ≤ T ^ 2 := by
  obtain ⟨ω, v, hω, hv⟩ := places N
  have d0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have s := fun j => pow_le_pow_left₀ (norm_nonneg _) (h (v j)) 2
  refine ⟨le_of_mul_le_mul_left ?_ d0, le_of_mul_le_mul_left ?_ d0⟩
  · rw [mul_left_comm, ← parseval N ω hω v hv, ← parseval N ω hω v hv, mul_sum]
    exact sum_le_sum fun j _ => by rw [map_mul, norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (s j) (sq_nonneg _)
  · rw [← parseval N ω hω v hv]; exact (sum_le_card_nsmul _ _ _ fun j _ => s j).trans_eq (by simp)
theorem nv_smul {T z} (T0 : 0 ≤ T) (h : Spec N T z) (x : ι → N.R) : nv N (z • x) ≤ T * nv N x :=
  abs_le_of_sq_le_sq' (by rw [mul_pow, nv_sq, nv_sq, mul_sum]; exact sum_le_sum fun j _ => (spec_mul N h _).1)
    (mul_nonneg T0 (nv_nonneg N x)) |>.2
theorem nv_add (x y : ι → N.R) : nv N (x + y) ≤ nv N x + nv N y := by
  have := norm_add_le (WithLp.toLp 2 fun p : ι × Fin d => N.b.repr (x p.1) p.2) (WithLp.toLp 2 fun p : ι × Fin d => N.b.repr (y p.1) p.2)
  simpa [EuclideanSpace.norm_eq, nv] using this
theorem nv_blocks (x : ι ⊕ κ → N.R) (t : κ → N.R) {a b c : ℝ} (h1 : nv N (fun i => x (.inl i)) ≤ a) (h2 : nv N (fun i => x (.inr i)) ≤ b)
    (k : nv N t ≤ c) : nv N (x - Sum.elim (0 : ι → N.R) t) ≤ √(a ^ 2 + (b + c) ^ 2) := Real.le_sqrt_of_sq_le (by
  have := pow_le_pow_left₀ (nv_nonneg N _) h1 2
  have := pow_le_pow_left₀ (nv_nonneg N _) ((nv_sub N _ _).trans (add_le_add h2 k)) 2
  simp only [nv_sq, Fintype.sum_sum_type, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero] at *
  linarith)
/-- the extracted shift under a link that caps the norm of its witness by C; S1, S2 bound the two blocks of the secret -/
theorem rx_cap (x s : ι ⊕ κ → N.R) (t : κ → N.R) {C S1 S2 Rt : ℝ} (h : nv N x ≤ C) (k : nv N t ≤ Rt) (h1 : nv N (fun i => s (.inl i)) ≤ S1)
    (h2 : nv N (fun i => s (.inr i)) ≤ S2) : nv N (x - Sum.elim (0 : ι → N.R) t + s) ≤ C + √(S1 ^ 2 + (Rt + S2) ^ 2) := by
  rw [sub_add_eq_add_sub, add_sub_assoc, add_comm Rt]
  exact (nv_add N _ _).trans (add_le_add h (nv_blocks N s t h1 h2 k))
/-- the extracted shift under a link that bounds the two blocks of its witness by R1, Re, as boxes alone do; S bounds the secret -/
theorem rx_box (x s : ι ⊕ κ → N.R) (t : κ → N.R) {R1 Re S Rt : ℝ} (h1 : nv N (fun i => x (.inl i)) ≤ R1) (h2 : nv N (fun i => x (.inr i)) ≤ Re)
    (k : nv N t ≤ Rt) (h : nv N s ≤ S) : nv N (x - Sum.elim (0 : ι → N.R) t + s) ≤ √(R1 ^ 2 + (Re + Rt) ^ 2) + S :=
  (nv_add N _ _).trans (add_le_add (nv_blocks N x t h1 h2 k) h)
/-- The objects; Y-points are t0 = t - b0. PL: L's tests on (r, -e'); PS: secrets; Rt: the filter on t_lo; Rx bounds the extracted shift (rx_cap, rx_box). -/
structure Par (ι κ : Type) [Fintype ι] [Fintype κ] where
  (Y VK Hh W1 : Type)
  [gY : AddCommGroup Y] [mY : Module N.R Y]
  f : (ι ⊕ κ → N.R) →ₗ[N.R] Y
  b0 : Y
  (del : VK → Y) (dh : Hh → Y) (gam : W1 → Y) (top : Y → Hh)
  tlo : Y → κ → N.R
  split : ∀ t, t = dh (top t) + f (Sum.elim 0 (tlo t))
  (B T0 Rt S Rx : ℝ)
  T00 : 0 ≤ T0
  (PL PS : (ι ⊕ κ → N.R) → Prop)
  hS : ∀ s, PS s → nv N s ≤ S
  hP : ∀ x t s, PL x → nv N t ≤ Rt → PS s → nv N (x - Sum.elim (0 : ι → N.R) t + s) ≤ Rx
attribute [instance] Par.gY Par.mY
variable {N} (p : Par N ι κ)
/-- extraction with x* = (z1 - z0 r, rh + z0 (e' + t_lo)), less z0 s, inside B + T0 Rx; the multiplier z0 rides in w -/
@[reducible] noncomputable def lin : Lin where
  X := ι ⊕ κ → N.R; Y := p.Y; C := {z // Spec N p.T0 z}; VK := p.VK; Hh := p.Hh; Wc := p.W1 × N.R
  f := p.f.toAddMonoidHom
  cX c := DistribSMul.toAddMonoidHom _ c.1
  cY c := DistribSMul.toAddMonoidHom _ c.1
  comm c x := p.f.map_smul c.1 x
  lift v := p.del v - p.b0; up h := p.dh h - p.b0; rep w := p.gam w.1
  top t := p.top (t + p.b0); low t := Sum.elim 0 (p.tlo (t + p.b0))
  split t := sub_eq_sub_iff_add_eq_add.2 (p.split _).symm
  V x := nv N x ≤ p.B; P x := p.PL x; S s := p.PS s; Gam x := nv N x ≤ p.B + p.T0 * p.Rx
  val t := nv N (p.tlo (t + p.b0)) ≤ p.Rt
  g3 c x x' t s k a b e := by
    have := (nv_smul N p.T00 c.2 _).trans (mul_le_mul_of_nonneg_left (p.hP _ _ _ (of_decide_eq_true b) k e) p.T00)
    simp only [DistribSMul.toAddMonoidHom_apply]
    rw [sub_sub, ← smul_add]
    exact (nv_sub N _ _).trans (add_le_add (of_decide_eq_true a) this)
/-- |a|^2 <= T0^2 + G^2 for a = (z0, v) -/
theorem norm_a {T G z} {v : ι → N.R} (h : Spec N T z) (g : nv N v ≤ G) :
    ∑ q : Option ι × Fin d, N.b.repr (q.1.elim z v : N.R) q.2 ^ 2 ≤ T ^ 2 + G ^ 2 := by
  have := nv_sq N fun o : Option ι => o.elim z v
  rw [nv, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_option] at this
  rw [this]; exact add_le_add (spec_mul N h 1).2 ((nv_sq N v).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) g 2))
/-- F(y) = f(y1, y2) - y0 rk is constant along u xt, xt = (1, x), f x = rk -/
theorem F_line {R X Y} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] (f : X →ₗ[R] Y) (x : X) (u : R) (y : R × X) :
    f (y + u • ((1 : R), x)).2 - (y + u • ((1 : R), x)).1 • f x = f y.2 - y.1 • f x := by simp [add_smul]
theorem square {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (o v : E) (h : v ≠ 0) (j : ℝ) :
    ‖o + j • v‖ ^ 2 = ‖o‖ ^ 2 - inner ℝ o v ^ 2 / ‖v‖ ^ 2 + ‖v‖ ^ 2 * (j + inner ℝ o v / ‖v‖ ^ 2) ^ 2 := by
  have := norm_ne_zero_iff.2 h
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp; ring
open Real in
/-- Poisson: a parity class of a line weighs at most (E / 2) sum_n exp(-pi^2 n^2 / (4 a)), E = sqrt(pi / a), for every centre -/
theorem poisson {a : ℝ} (h : 0 < a) (s : ℝ) : ∑' u : ℤ, exp (-a * (2 * u + s) ^ 2) ≤ √(π / a) / 2 * ∑' n : ℤ, exp (-π ^ 2 * n ^ 2 / (4 * a)) := by
  have p := pi_pos
  have k := Complex.tsum_exp_neg_quadratic (a := (4 * a / π : ℝ)) (by rw [Complex.ofReal_re]; positivity) (-2 * a * s / π : ℝ)
  have e : ∀ n : ℤ, ‖Complex.exp (-π / (4 * a / π : ℝ) * (n + Complex.I * (-2 * a * s / π : ℝ)) ^ 2)‖ =
      exp (a * s ^ 2) * exp (-π ^ 2 * n ^ 2 / (4 * a)) := fun n => by
    rw [Complex.norm_exp, ← exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.re_ofReal_mul]
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
    congr 1; field_simp; ring
  have l : ∀ n : ℤ, Complex.exp (-π * (4 * a / π : ℝ) * n ^ 2 + 2 * π * (-2 * a * s / π : ℝ) * n) =
      (exp (a * s ^ 2) * exp (-a * (2 * n + s) ^ 2) : ℝ) := fun n => by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    rw [← exp_add, Complex.ofReal_exp]; congr 1; push_cast; field_simp; ring
  have sm : Summable fun n : ℤ => exp (-π ^ 2 * n ^ 2 / (4 * a)) := by
    have := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := π / (4 * a)) (by positivity) 0
    refine this.congr fun n => ?_
    simp only [pow_zero, one_mul]; congr 1; ring
  simp only [l] at k
  rw [← Complex.ofReal_tsum, tsum_mul_left] at k
  have k := congrArg norm k
  rw [Complex.norm_real, norm_mul (1 / _), norm_div, norm_one, show (1 / 2 : ℂ) = (1 / 2 : ℝ) by simp,
    Complex.norm_cpow_real, Complex.norm_real, norm_of_nonneg (show 0 ≤ 4 * a / π by positivity), ← sqrt_eq_rpow] at k
  refine le_of_mul_le_mul_left ((le_abs_self _).trans (k.le.trans ?_)) (exp_pos (a * s ^ 2))
  rw [mul_left_comm, ← tsum_mul_left, show 1 / √(4 * a / π) = √(π / a) / 2 by
    rw [sqrt_div' _ p.le, sqrt_div' _ h.le, sqrt_mul' _ h.le, show √4 = 2 by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num]; field_simp]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (sm.mul_left _).hasSum fun n => (e n).le) (by positivity)
/-- four turns by an eighth root (p + i q, p^2 = q^2 = 1/2) bound the modulus; cos^2(pi/8) = (2 + sqrt 2)/4 -/
theorem octagon (η w : ℂ) (M : ℝ) (hp : η.re ^ 2 = 1 / 2) (hq : η.im ^ 2 = 1 / 2) (h : ∀ t < 4, |(η ^ t * w).re| ≤ M) :
    Real.cos (Real.pi / 8) * ‖w‖ ≤ M := by
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); have r0 := Real.sqrt_nonneg 2
  have M0 := (abs_nonneg _).trans (h 0 (by norm_num))
  have sq := fun t l => sq_le_sq' (abs_le.1 (h t l)).1 (abs_le.1 (h t l)).2
  have h0 := sq 0 (by norm_num); have h1 := sq 1 (by norm_num); have h2 := sq 2 (by norm_num); have h3 := sq 3 (by norm_num)
  simp only [pow_succ η, pow_zero, one_mul, Complex.mul_re, Complex.mul_im] at h0 h1 h2 h3
  refine abs_le_of_sq_le_sq' ?_ M0 |>.2
  rw [mul_pow, Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
  generalize η.re = p at *; generalize η.im = q at *; generalize w.re = x at *; generalize w.im = y at *; generalize √2 = ρ at *
  have a2 : y ^ 2 ≤ M ^ 2 := h2.trans_eq' (by grind)
  have a1 : (x ^ 2 + y ^ 2) / 2 - 2 * p * q * (x * y) ≤ M ^ 2 := h1.trans_eq' (by grind)
  have a3 : (x ^ 2 + y ^ 2) / 2 + 2 * p * q * (x * y) ≤ M ^ 2 := h3.trans_eq' (by grind)
  have a4 : x ^ 2 * y ^ 2 ≤ (M ^ 2 - (x ^ 2 + y ^ 2) / 2) ^ 2 :=
    (sq_le_sq' (a := 2 * p * q * (x * y)) (by linarith) (by linarith)).trans_eq' (by grind)
  have a5 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 a2)
  rw [← _root_.sq, ← _root_.sq]
  generalize x ^ 2 = X at *; generalize y ^ 2 = Z at *
  have m := sq_nonneg M; generalize M ^ 2 = m' at *
  have a6 : 2 * ρ * m' ≤ 4 * m' - (X + Z) := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  nlinarith
open scoped ENNReal in
/-- simulation up to a factor: a simulator S with T <= γ S where M lives (a finite box) and mass at most |T| - d -/
theorem ratio {Z : Type} {M T S : Z → ℝ≥0∞} {γ d} (a : ∀ z, M z ≤ T z) (b : ∑' z, T z ≤ ∑' z, M z + d) (d0 : d ≠ ⊤) (g : 1 ≤ γ)
    (s : ∀ z, M z ≠ 0 → T z ≤ γ * S z) (m : ∑' z, S z + d ≤ ∑' z, T z) (φ) : ex M φ ≤ γ * ex S φ := by
  rw [ex, ex, mul_add, ← ENNReal.tsum_mul_left]
  exact add_le_add (ENNReal.tsum_le_tsum fun z => by
      by_cases h : M z = 0; · simp [h]
      rw [← mul_assoc]; exact mul_le_mul_left ((a z).trans (s z h)) _)
    ((mul_le_mul_left (tsub_le_tsub_left (ENNReal.le_of_add_le_add_right d0 (m.trans b)) 1) _).trans (le_mul_of_one_le_left zero_le g))
open scoped ENNReal in
/-- under a fresh c of law u, the masses on (c, z) lie under a T free of the witness and of H, and miss at most d -/
theorem fresh {Y I : Type} [AddCommGroup Y] {P : Pub Y I} (x : Wit P) (u : (I → Bool) → ℝ≥0∞) (u1 : ∑' c, u c = 1) :
    let M := fun o : (I → Bool) × Y => u o.1 * x.pass (fun _ => o.1) fun z => if z = o.2 then 1 else 0
    let T := fun o : (I → Bool) × Y => u o.1 * if Fits P (fun _ => o.1) P.l o.2 then P.D o.2 / P.W0 else 0
    (∀ o, M o ≤ T o) ∧ ∑' o, T o ≤ ∑' o, M o + P.d := by
  have l := fun c : I → Bool => sweep_law x (c := fun _ => c) fun _ _ _ _ => rfl
  refine ⟨fun o => mul_le_mul_right (((l _).1 _).trans_eq (by rw [tgt, tsum_eq_single o.2 fun u e => by simp [e]]; simp)) _, ?_⟩
  rw [show P.d = ∑' c, u c * P.d by rw [ENNReal.tsum_mul_right, u1, one_mul]]
  simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun c => mul_le_mul_right ?_ _
  simpa [tgt, pass_sum x _ fun _ => 1] using (l c).2.1 (fun _ => 1) fun _ => le_rfl
end ManyMessageSet
end EitherOrderSigning
#print axioms EitherOrderSigning.forge_bound
#print axioms EitherOrderSigning.ManyMessageSet.rx_cap
#print axioms EitherOrderSigning.ManyMessageSet.rx_box
#print axioms EitherOrderSigning.ManyMessageSet.lin
#print axioms EitherOrderSigning.ManyMessageSet.norm_a
#print axioms EitherOrderSigning.ManyMessageSet.poisson
#print axioms EitherOrderSigning.ManyMessageSet.octagon
#print axioms EitherOrderSigning.ManyMessageSet.ratio
#print axioms EitherOrderSigning.ManyMessageSet.fresh
