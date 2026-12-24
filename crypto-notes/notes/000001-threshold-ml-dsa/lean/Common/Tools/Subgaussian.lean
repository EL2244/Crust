import Common.Tools.Product
import Common.Tools.SubgaussianReal
import Common.Tools.GaussMass
/-! # Subgaussian vectors and their squared lengths

A vector has the proxy `v` if each linear form in it has at most the generating function of the normal case with variance
`v` a coordinate. Nonnegative quadratic forms and the squared length then have the tails of the normal case. -/
noncomputable section
namespace Common.Subgaussian
open Classical Finset Real MeasureTheory
open scoped ENNReal
variable {X ι κ β : Type} [Fintype ι] [Fintype κ] {P : PMF X} {φ : X → ι → ℝ} {v : ℝ}

/-- The vector `φ x`, for `x` drawn from `P`, has the variance proxy `v`. -/
def Proxy (P : PMF X) (φ : X → ι → ℝ) (v : ℝ) : Prop := ∀ a : ι → ℝ,
  mean P (fun x => .ofReal (exp (∑ i, a i * φ x i))) ≤ .ofReal (exp (v * (∑ i, a i ^ 2) / 2))
/-- The value `f b`, for `b` drawn from `p`, has the variance proxy `v`. -/
def Proxy1 (p : PMF β) (f : β → ℝ) (v : ℝ) : Prop := ∀ l : ℝ,
  mean p (fun b => .ofReal (exp (l * f b))) ≤ .ofReal (exp (v * l ^ 2 / 2))

theorem mean_pi_prod {B : κ → Type} (P : ∀ k, PMF (B k)) (g : ∀ k, B k → ℝ≥0∞) :
    mean (Subgaussian.pi P) (fun y => ∏ k : κ, g k (y k)) = ∏ k : κ, mean (P k) (g k) := by
  unfold mean; simp only [pi_apply, ← prod_mul_distrib]; exact tsum_pi fun k b => P k b * g k b
theorem ofReal_exp_sum {α : Type} (s : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (exp (∑ k ∈ s, f k)) = ∏ k ∈ s, ENNReal.ofReal (exp (f k)) := by
  rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun k _ => (exp_pos _).le]
theorem Proxy1.pi {p : PMF β} {f : β → ℝ} (h : Proxy1 p f v) : Proxy (Subgaussian.pi fun _ : ι => p) (fun x i => f (x i)) v := by
  intro a
  calc mean (Subgaussian.pi fun _ : ι => p) (fun x => .ofReal (exp (∑ i, a i * f (x i))))
      = ∏ i, mean p (fun b => .ofReal (exp (a i * f b))) := by
        simp_rw [ofReal_exp_sum]; exact mean_pi_prod (fun _ => p) fun i b => .ofReal (exp (a i * f b))
    _ ≤ ∏ i, ENNReal.ofReal (exp (v * a i ^ 2 / 2)) := prod_le_prod' fun i _ => h (a i)
    _ = ENNReal.ofReal (exp (v * (∑ i, a i ^ 2) / 2)) := by rw [← ofReal_exp_sum, mul_sum, sum_div]

/-- A centred discrete Gaussian has the proxy `s²`. -/
theorem proxy_gauss {s : ℝ} (hs : 0 < s) : Proxy1 (gauss s 0) (fun z => (z : ℝ)) (s ^ 2) := by
  intro l
  have hs' : s ≠ 0 := hs.ne'
  have t0 := Gauss.theta_pos hs 0
  have key : ∀ z : ℤ, gauss s 0 z * .ofReal (exp (l * z)) =
      .ofReal (exp (s ^ 2 * l ^ 2 / 2) / Gauss.theta s 0 * Gauss.rho s ((z : ℝ) - s ^ 2 * l)) := by
    intro z
    rw [Gauss.gauss_apply hs', ← ENNReal.ofReal_mul (div_nonneg (Gauss.rho_pos _ _).le t0.le)]
    congr 1
    unfold Gauss.rho
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, mul_comm (exp _), ← exp_add]
    congr 2
    field_simp
    ring
  unfold mean
  simp_rw [key]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (div_nonneg (exp_pos _).le t0.le) (Gauss.rho_pos _ _).le)
    ((Gauss.summable_rho hs _).mul_left _), tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  have ht := Gauss.theta_le_zero hs (s ^ 2 * l)
  rw [show (∑' z : ℤ, Gauss.rho s ((z : ℝ) - s ^ 2 * l)) = Gauss.theta s (s ^ 2 * l) from rfl,
    div_mul_eq_mul_div, mul_div_assoc]
  calc exp (s ^ 2 * l ^ 2 / 2) * (Gauss.theta s (s ^ 2 * l) / Gauss.theta s 0)
      ≤ exp (s ^ 2 * l ^ 2 / 2) * 1 := by gcongr; exact (div_le_one t0).2 ht
    _ = _ := mul_one _

/-- A uniform centred residue modulo an odd `n` has the proxy `n²/12`. -/
theorem proxy_centred {n : ℕ} [NeZero n] (hn : Odd n) :
    Proxy1 (PMF.uniformOfFintype (ZMod n)) (fun u => (u.valMinAbs : ℝ)) (n ^ 2 / 12) := by
  intro l
  obtain ⟨m, hm⟩ := hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have inj : Function.Injective (ZMod.valMinAbs (n := n)) := fun a b h => ZMod.valMinAbs_inj.1 h
  have sub : univ.image (ZMod.valMinAbs (n := n)) ⊆ (range n).image fun i : ℕ => (i : ℤ) - m := by
    intro j hj
    obtain ⟨u, -, rfl⟩ := mem_image.1 hj
    have h1 := ZMod.natAbs_valMinAbs_le u
    have h2 : n / 2 = m := by omega
    rw [mem_image]
    refine ⟨(u.valMinAbs + m).toNat, ?_, ?_⟩
    · rw [mem_range]; omega
    · omega
  have injm : Set.InjOn (fun i : ℕ => (i : ℤ) - m) (range n : Set ℕ) := fun a _ b _ h => by simpa using h
  have hsum : ∑ u : ZMod n, exp (l * u.valMinAbs) ≤ ∑ i ∈ range n, exp (l * ((i : ℝ) - m)) := by
    calc ∑ u : ZMod n, exp (l * u.valMinAbs) = ∑ j ∈ univ.image (ZMod.valMinAbs (n := n)), exp (l * j) :=
          (sum_image (s := univ) (g := ZMod.valMinAbs) (f := fun j : ℤ => exp (l * (j : ℝ)))
            fun a _ b _ h => inj h).symm
      _ ≤ ∑ j ∈ (range n).image (fun i : ℕ => (i : ℤ) - m), exp (l * j) :=
          sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (exp_pos _).le
      _ = _ := by rw [sum_image injm]; push_cast; rfl
  have hb := sum_centred_le hm l
  unfold mean
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  rw [← mul_sum]
  have hsum' : ∑ u : ZMod n, ENNReal.ofReal (exp (l * u.valMinAbs)) = .ofReal (∑ u : ZMod n, exp (l * u.valMinAbs)) :=
    (ENNReal.ofReal_sum_of_nonneg fun u _ => (exp_pos _).le).symm
  rw [hsum', show ((n : ℝ≥0∞))⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹ by rw [ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ hn0]
  calc _ ≤ _ := hsum.trans hb
    _ = _ := by congr 2; ring

theorem measurable_w_lin (c : ℝ) : Measurable fun g => ENNReal.ofReal (w g * exp (c * g)) :=
  (Continuous.measurable (by unfold w; fun_prop)).ennreal_ofReal
theorem mean_lintegral [Countable X] (P : PMF X) (F : X → ℝ → ℝ≥0∞) (hF : ∀ x, Measurable (F x)) :
    mean P (fun x => ∫⁻ g, F x g) = ∫⁻ g, mean P fun x => F x g := by
  unfold mean
  rw [lintegral_tsum fun x => ((hF x).const_mul _).aemeasurable]
  congr 1; funext x; rw [lintegral_const_mul _ (hF x)]
omit [Fintype κ] in
theorem Proxy.quad_aux [Countable X] (h : Proxy P φ v) {e : κ → ι → ℝ}
    (he : ∀ k l, ∑ i, e k i * e l i = if k = l then 1 else 0) {μ : κ → ℝ} (h0 : ∀ k, 0 ≤ μ k) (h1 : ∀ k, v * μ k < 1)
    (s : Finset κ) : ∀ a : ι → ℝ, (∀ k ∈ s, ∑ i, a i * e k i = 0) →
    mean P (fun x => .ofReal (exp (∑ i, a i * φ x i + ∑ k ∈ s, μ k * (∑ i, e k i * φ x i) ^ 2 / 2))) ≤
      .ofReal (exp (v * (∑ i, a i ^ 2) / 2) * ∏ k ∈ s, (√(1 - v * μ k))⁻¹) := by
  induction s using Finset.induction_on with
  | empty => intro a _; simpa using h a
  | insert k0 s hk ih =>
    intro a ha
    have ha0 : ∑ i, a i * e k0 i = 0 := ha k0 (mem_insert_self _ _)
    set a' : ℝ → ι → ℝ := fun g i => a i + √(μ k0) * g * e k0 i
    have hs : ∀ g, ∀ k ∈ s, ∑ i, a' g i * e k i = 0 := by
      intro g k hk'
      have hne : k0 ≠ k := fun h => hk (h ▸ hk')
      have : ∑ i, a' g i * e k i = ∑ i, a i * e k i + √(μ k0) * g * ∑ i, e k0 i * e k i := by
        simp only [a', add_mul, sum_add_distrib, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
      rw [this, he k0 k, if_neg hne, ha k (mem_insert_of_mem hk')]; ring
    have hsq : ∀ g, ∑ i, a' g i ^ 2 = ∑ i, a i ^ 2 + μ k0 * g ^ 2 := by
      intro g
      have : ∑ i, a' g i ^ 2 = ∑ i, a i ^ 2 + 2 * (√(μ k0) * g) * ∑ i, a i * e k0 i +
          (√(μ k0) * g) ^ 2 * ∑ i, e k0 i * e k0 i := by
        simp only [a', mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [this, ha0, he k0 k0, if_pos rfl, mul_pow, Real.sq_sqrt (h0 k0)]; ring
    set B : X → ℝ := fun x => ∑ k ∈ s, μ k * (∑ i, e k i * φ x i) ^ 2 / 2
    have key : ∀ x, ENNReal.ofReal (exp (∑ i, a i * φ x i + ∑ k ∈ insert k0 s, μ k * (∑ i, e k i * φ x i) ^ 2 / 2)) =
        ∫⁻ g, .ofReal (w g) * .ofReal (exp (∑ i, a' g i * φ x i + B x)) := by
      intro x
      set y := ∑ i, e k0 i * φ x i
      have e1 : ∀ g, ENNReal.ofReal (w g) * .ofReal (exp (∑ i, a' g i * φ x i + B x)) =
          .ofReal (exp (∑ i, a i * φ x i + B x)) * .ofReal (w g * exp ((√(μ k0) * y) * g)) := by
        intro g
        rw [← ENNReal.ofReal_mul (w_pos g).le, ← ENNReal.ofReal_mul (exp_pos _).le]
        congr 1
        have : ∑ i, a' g i * φ x i = ∑ i, a i * φ x i + √(μ k0) * y * g := by
          simp only [a', y, add_mul, sum_add_distrib]; congr 1
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
        rw [this, mul_left_comm, ← exp_add]; congr 2; ring
      simp_rw [e1]
      rw [lintegral_const_mul _ (measurable_w_lin _), lintegral_w_lin, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 2
      rw [sum_insert hk, mul_pow, Real.sq_sqrt (h0 k0)]; simp only [B, y]; ring
    simp_rw [key]
    have hw : Measurable fun g => ENNReal.ofReal (w g) := (Continuous.measurable (by unfold w; fun_prop)).ennreal_ofReal
    have hm : ∀ x, Measurable fun g => ENNReal.ofReal (w g) * .ofReal (exp (∑ i, a' g i * φ x i + B x)) :=
      fun x => hw.mul (Continuous.measurable (by simp only [a']; fun_prop)).ennreal_ofReal
    rw [mean_lintegral P (fun x g => ENNReal.ofReal (w g) * .ofReal (exp (∑ i, a' g i * φ x i + B x))) hm]
    have bound : ∀ g, mean P (fun x => ENNReal.ofReal (w g) * .ofReal (exp (∑ i, a' g i * φ x i + B x))) ≤
        .ofReal (exp (v * (∑ i, a i ^ 2) / 2) * ∏ k ∈ s, (√(1 - v * μ k))⁻¹) * .ofReal (w g * exp ((v * μ k0) * g ^ 2 / 2)) := by
      intro g
      rw [mean_mul]
      have := ih (a' g) (hs g)
      calc ENNReal.ofReal (w g) * mean P (fun x => .ofReal (exp (∑ i, a' g i * φ x i + B x)))
          ≤ .ofReal (w g) * .ofReal (exp (v * (∑ i, a' g i ^ 2) / 2) * ∏ k ∈ s, (√(1 - v * μ k))⁻¹) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (w_pos g).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hsq, mul_add, add_div, exp_add]; ring_nf
    calc ∫⁻ g, mean P (fun x => ENNReal.ofReal (w g) * .ofReal (exp (∑ i, a' g i * φ x i + B x)))
        ≤ ∫⁻ g, .ofReal (exp (v * (∑ i, a i ^ 2) / 2) * ∏ k ∈ s, (√(1 - v * μ k))⁻¹) *
          .ofReal (w g * exp ((v * μ k0) * g ^ 2 / 2)) := lintegral_mono bound
      _ = _ := by
        rw [lintegral_const_mul _ (Continuous.measurable (by unfold w; fun_prop)).ennreal_ofReal, lintegral_w_sq (h1 k0),
          ← ENNReal.ofReal_mul (by positivity), prod_insert hk]
        congr 1; ring
/-- The generating function of `∑ μ_k ⟨e_k, φ x⟩²/2` for orthonormal `e_k`. -/
theorem Proxy.quad [Countable X] (h : Proxy P φ v) {e : κ → ι → ℝ}
    (he : ∀ k l, ∑ i, e k i * e l i = if k = l then 1 else 0)
    {μ : κ → ℝ} (h0 : ∀ k, 0 ≤ μ k) (h1 : ∀ k, v * μ k < 1) :
    mean P (fun x => .ofReal (exp (∑ k, μ k * (∑ i, e k i * φ x i) ^ 2 / 2))) ≤ .ofReal (∏ k, (√(1 - v * μ k))⁻¹) := by
  have := h.quad_aux he h0 h1 univ 0 (fun k _ => by simp)
  simpa using this
/-- Markov's inequality on the generating function. -/
theorem markov (P : PMF X) (f : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) :
    mean P (fun x => if f x ≤ T then 0 else 1) ≤ .ofReal (exp (-(t * T))) * mean P fun x => .ofReal (exp (t * f x)) := by
  rw [← mean_mul]
  refine mean_mono P fun x _ => ?_
  split_ifs with hx
  · exact zero_le
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [one_le_exp_iff]; nlinarith [not_le.1 hx]
/-- The tail of the squared length. -/
theorem Proxy.len [Countable X] (h : Proxy P φ v) (hv : 0 < v) {y T : ℝ} (hy : 0 ≤ y)
    (hT : Fintype.card ι * v * (1 + y) ≤ T) :
    mean P (fun x => if ∑ i, φ x i ^ 2 ≤ T then 0 else 1) ≤
      .ofReal (exp (-(Fintype.card ι * y ^ 2 / (4 * (1 + y))))) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set u := y / (1 + y)
  set t := u / (2 * v)
  have hy1 : 0 < 1 + y := by linarith
  have hu0 : 0 ≤ u := div_nonneg hy hy1.le
  have hu1 : u < 1 := (div_lt_one hy1).2 (by linarith)
  have ht : 0 ≤ t := div_nonneg hu0 (by linarith)
  have hvt : v * (2 * t) = u := by simp only [t]; field_simp
  have hq := h.quad (e := fun k i => if k = i then (1 : ℝ) else 0)
    (fun k l => by by_cases hkl : k = l <;> simp [hkl, Finset.sum_ite_eq])
    (μ := fun _ => 2 * t) (fun _ => by positivity) (fun _ => by rw [hvt]; exact hu1)
  have e1 : ∀ x, ∑ k, (2 * t) * (∑ i, (if k = i then (1 : ℝ) else 0) * φ x i) ^ 2 / 2 = t * ∑ i, φ x i ^ 2 := by
    intro x
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hq' : mean P (fun x => ENNReal.ofReal (exp (t * ∑ i, φ x i ^ 2))) ≤ .ofReal (∏ _k : ι, (√(1 - u))⁻¹) := by
    have e2 : (fun x => ENNReal.ofReal (exp (t * ∑ i, φ x i ^ 2))) =
        fun x => ENNReal.ofReal (exp (∑ k, (2 * t) * (∑ i, (if k = i then (1 : ℝ) else 0) * φ x i) ^ 2 / 2)) := by
      funext x; rw [e1]
    rw [e2]; simpa only [hvt] using hq
  refine (markov P (fun x => ∑ i, φ x i ^ 2) ht T).trans ?_
  refine (mul_le_mul' le_rfl hq').trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [prod_const, card_univ]
  have hb := inv_sqrt_le (u := u) (U := u) (abs_of_nonneg hu0).le hu1
  have hsq : 0 ≤ (√(1 - u))⁻¹ := by positivity
  calc exp (-(t * T)) * (√(1 - u))⁻¹ ^ Fintype.card ι
      ≤ exp (-(t * T)) * exp (u / 2 + u ^ 2 / (4 * (1 - u))) ^ Fintype.card ι := by gcongr
    _ = exp (-(t * T) + m * (u / 2 + u ^ 2 / (4 * (1 - u)))) := by rw [← Real.exp_nat_mul, ← exp_add]
    _ ≤ exp (-(m * y ^ 2 / (4 * (1 + y)))) := by
        apply exp_le_exp.2
        have hT' : t * (m * v * (1 + y)) ≤ t * T := mul_le_mul_of_nonneg_left hT ht
        have h1 : t * (m * v * (1 + y)) = m * y / 2 := by simp only [t, u]; field_simp
        have h1u : 1 - u = 1 / (1 + y) := by simp only [u]; field_simp; ring
        have h2 : m * (u / 2 + u ^ 2 / (4 * (1 - u))) = m * y / 2 - m * y ^ 2 / (4 * (1 + y)) := by
          rw [h1u]; simp only [u]; field_simp; ring
        linarith
end Common.Subgaussian
