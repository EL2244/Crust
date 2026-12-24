import LowerBounds.Certificates.Proof.Curve
import LowerBounds.Certificates.Statement.Batch
/-! # A short signed string: the search, the symmetry and the two error terms -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function
open scoped ENNReal NNReal

namespace Scheme
variable {ι Ω Str St V F : Type} (P : Scheme ι Ω Str St V)

/-- The chance that a batch shows `b`. -/
def hit (b : Str) : ℝ≥0∞ := mean P.batch fun ω => ind (P.signed ω = b)
/-- The chance that a batch does not show `b`. -/
def miss (b : Str) : ℝ≥0∞ := mean P.batch fun ω => ind (¬ P.signed ω = b)
/-- The mean number of batches that the search draws. -/
def tries (b : Str) (n : ℕ) : ℝ≥0∞ := ∑ k ∈ range n, P.miss b ^ k

theorem hit_add_miss (b : Str) : P.hit b + P.miss b = 1 := mean_ind_add_not _ _

theorem tries_succ (b : Str) (n : ℕ) : P.tries b (n + 1) = 1 + P.miss b * P.tries b n := by
  simp [tries, sum_range_succ', pow_succ', mul_sum, add_comm]

theorem tries_hit (b : Str) (n : ℕ) : P.tries b n * P.hit b + P.miss b ^ n = 1 := by
  induction n with
  | zero => simp [tries]
  | succ n ih =>
    calc P.tries b (n + 1) * P.hit b + P.miss b ^ (n + 1)
        = P.hit b + P.miss b * (P.tries b n * P.hit b + P.miss b ^ n) := by rw [tries_succ]; ring
      _ = 1 := by rw [ih, mul_one, hit_add_miss]

theorem mean_search (b : Str) (n : ℕ) (g : Option Ω → ℝ≥0∞) :
    mean (P.search b n) g =
      P.tries b n * mean P.batch (fun ω => ind (P.signed ω = b) * g (some ω)) + P.miss b ^ n * g none := by
  induction n with
  | zero => simp [search, tries]
  | succ n ih =>
    have : ∀ ω, mean (if P.signed ω = b then pure (some ω) else P.search b n) g =
        ind (P.signed ω = b) * g (some ω) + ind (¬ P.signed ω = b) * mean (P.search b n) g := fun ω => by
      by_cases h : P.signed ω = b <;> simp [h, ind]
    rw [search, mean_bind']
    simp only [this]
    rw [mean_add, mean_mul_const, ih, tries_succ]
    change _ + P.miss b * _ = _
    ring

theorem search_faithful (n : ℕ) :
    P.Faithful (fun b => P.search b n) (fun b => P.tries b n) fun b => P.miss b ^ n := fun b g => P.mean_search b n g

variable {P} {R : Str → PMF (Option Ω)} {t m : Str → ℝ≥0∞}

theorem Faithful.one (h : P.Faithful R t m) (b : Str) : t b * P.hit b + m b = 1 := by
  have := h b fun _ => 1
  simp only [mean_const, mul_one] at this
  exact this.symm

theorem Faithful.apply_none (h : P.Faithful R t m) (b : Str) : R b none = m b := by
  have := h b fun o => ind (o = none)
  rw [mean_ind_eq] at this
  simpa [ind, mean_const] using this

theorem Faithful.fails (h : P.Faithful R t m) : P.fails R = mean P.batch fun r => m (P.signed r) :=
  mean_congr _ fun _ _ => h.apply_none _

variable (P) in
/-- The mean of a function of the real batch and of the batch on whose states the corrupt set runs. -/
def pair (R : Str → PMF (Option Ω)) (h : Ω → Ω → ℝ≥0∞) : ℝ≥0∞ :=
  mean P.batch fun r => mean (R (P.signed r)) fun o => h r (o.getD r)

theorem Faithful.pair_eq (hR : P.Faithful R t m) (h : Ω → Ω → ℝ≥0∞) : P.pair R h =
    mean P.batch (fun r => mean P.batch fun ω => t (P.signed r) * (ind (P.signed ω = P.signed r) * h r ω)) +
      mean P.batch fun r => m (P.signed r) * h r r := by
  simp only [pair, hR _ _, mean_add, mean_mul, Option.getD_some, Option.getD_none]

/-- The pair has a symmetric distribution, and both batches show one string. -/
theorem Faithful.pair_swap (hR : P.Faithful R t m) {h h' : Ω → Ω → ℝ≥0∞}
    (e : ∀ r ω, P.signed ω = P.signed r → h r ω = h' ω r) : P.pair R h = P.pair R h' := by
  rw [hR.pair_eq, hR.pair_eq, mean_comm]
  congr 1
  · refine mean_congr _ fun r _ => mean_congr _ fun ω _ => ?_
    by_cases c : P.signed r = P.signed ω
    · rw [e ω r c, c]
    · rw [ind_neg c, ind_neg (Ne.symm c)]; simp
  · exact mean_congr _ fun r _ => by rw [e r r rfl]

variable (P) in
theorem mean_swap (C : Finset (Option ι)) (R : Str → PMF (Option Ω)) (g : Run ι Ω St → ℝ≥0∞) :
    mean (P.swapWith C R) g = P.pair R fun r ω =>
      mean (P.rest (P.signed r) fun i => if i ∈ C then P.state ω i else P.state r i) fun v =>
        g ⟨r, fun i => if i ∈ C then P.state ω i else P.state r i, v⟩ := by
  simp only [swapWith, pair, mean_bind', mean_pure']

/-- The verdict has one distribution, whether `C` or its complement attacks. -/
theorem Faithful.verdict_compl [Fintype ι] (hR : P.Faithful R t m) (C : Finset (Option ι))
    (E : Option (Option ι) → Prop) :
    chance (P.swapWith C R) (fun ρ => E ρ.verdict) = chance (P.swapWith Cᶜ R) fun ρ => E ρ.verdict := by
  rw [chance_eq, chance_eq, mean_swap, mean_swap]
  refine congrArg _ (hR.pair_swap fun r ω c => ?_)
  rw [c]
  refine congrArg₂ _ (congrArg _ (funext fun i => ?_)) rfl
  by_cases hi : i ∈ C <;> simp [hi]

variable (P) in
theorem mean_signed [Fintype Str] (G : Str → ℝ≥0∞) :
    mean P.batch (fun r => G (P.signed r)) = ∑ b, G b * P.hit b := by
  simp only [hit, ← mean_mul]
  rw [← mean_sum]
  refine mean_congr _ fun r _ => ?_
  rw [sum_eq_single (P.signed r) (fun b _ hb => by rw [ind_neg (Ne.symm hb), mul_zero]) (by simp), ind_pos rfl, mul_one]

/-- A value with masses at most `δ` agrees in the two batches only if the redraw fails or with chance `K δ`. -/
theorem Faithful.pair_agree [Fintype Str] (hR : P.Faithful R t m) {X : Type} (a : Ω → X) {δ : ℝ≥0∞}
    (hδ : ∀ v, mean P.batch (fun ω => ind (a ω = v)) ≤ δ) :
    P.pair R (fun r ω => ind (a ω = a r)) ≤ Fintype.card Str * δ + P.fails R := by
  rw [hR.pair_eq, hR.fails]
  refine add_le_add ?_ ?_
  · calc _ ≤ mean P.batch fun r => t (P.signed r) * δ := by
          refine mean_mono _ fun r _ => ?_
          rw [mean_mul]
          refine mul_le_mul_right ((mean_mono _ fun ω _ => ?_).trans (hδ (a r))) _
          exact mul_le_of_le_one_left' (ind_le_one _)
      _ = ∑ b, t b * δ * P.hit b := P.mean_signed fun b => t b * δ
      _ ≤ ∑ _b : Str, δ := sum_le_sum fun b _ => by
          rw [mul_right_comm]
          exact mul_le_of_le_one_left' (le_self_add.trans (hR.one b).le)
      _ = _ := by simp
  · exact mean_mono _ fun r _ => by rw [ind_pos rfl, mul_one]

theorem fails_ne_top : P.fails R ≠ ⊤ := mean_ne_top _ fun _ => PMF.coe_le_one _ _

variable (P)

theorem miss_hit (b : Str) {n : ℕ} (hn : 1 ≤ n) : (P.miss b ^ n * P.hit b).toReal ≤ 1 / (Real.exp 1 * n) := by
  have h1 : P.hit b ≠ ⊤ := mean_ind_ne_top _ _
  have h2 : P.miss b ≠ ⊤ := mean_ind_ne_top _ _
  have h := congrArg ENNReal.toReal (P.hit_add_miss b)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  set x := (P.hit b).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (P.miss b).toReal ^ n ≤ Real.exp (-(n * x)) := by
    rw [show -(n * x) = n * -x by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith [Real.add_one_le_exp (-x)]) n
  have e2 : n * x ≤ Real.exp (n * x - 1) := by linarith [Real.add_one_le_exp (n * x - 1)]
  rw [le_div_iff₀ (by positivity)]
  calc (P.miss b).toReal ^ n * x * (Real.exp 1 * n) ≤ Real.exp (-(n * x)) * x * (Real.exp 1 * n) := by gcongr
    _ = Real.exp (-(n * x)) * Real.exp 1 * (n * x) := by ring
    _ ≤ Real.exp (-(n * x)) * Real.exp 1 * Real.exp (n * x - 1) := by gcongr
    _ = 1 := by rw [← Real.exp_add, ← Real.exp_add]; simp

/-- The search gives up with chance at most `K/(e n)`. -/
theorem fails_search [Fintype Str] {n : ℕ} (hn : 1 ≤ n) :
    (P.fails fun b => P.search b n).toReal ≤ Fintype.card Str / (Real.exp 1 * n) := by
  have fin : ∀ b, P.miss b ^ n * P.hit b ≠ ⊤ := fun b =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (mean_ind_ne_top _ _)) (mean_ind_ne_top _ _)
  rw [(P.search_faithful n).fails, P.mean_signed fun b => P.miss b ^ n, ENNReal.toReal_sum fun b _ => fin b]
  exact (sum_le_sum fun b _ => P.miss_hit b hn).trans (by simp [div_eq_mul_inv])

end Scheme

/-- A weighted sum of uniform shares is uniform. -/
theorem sum_unif {A V F : Type} [Fintype A] [Field F] [AddCommGroup V] [Module F V] [Fintype V] (w : A → F) (i₀ : A)
    (hw : w i₀ ≠ 0) (v : V) : mean (unif (A → V)) (fun s => ind (∑ i, w i • s i = v)) = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have shift : ∀ u : V, mean (unif (A → V)) (fun s => ind (∑ i, w i • s i = u)) =
      mean (unif (A → V)) fun s => ind (∑ i, w i • s i = v) := fun u => by
    conv_lhs => rw [← unif_map_add (Pi.single i₀ ((w i₀)⁻¹ • (u - v)) : A → V), mean_map]
    refine mean_congr _ fun s _ => ind_congr ?_
    have : ∑ i, w i • (Pi.single i₀ ((w i₀)⁻¹ • (u - v)) : A → V) i = u - v := by
      rw [sum_eq_single i₀ (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hw,
        one_smul]
    simp only [Pi.add_apply, smul_add, sum_add_distrib, this]
    constructor <;> intro h
    · exact add_left_cancel (a := u - v) (by rw [h]; abel)
    · rw [h]; abel
  have total : ∑ u : V, mean (unif (A → V)) (fun s => ind (∑ i, w i • s i = u)) = 1 := by
    rw [← mean_sum, ← mean_const (unif (A → V)) 1]
    refine mean_congr _ fun s _ => ?_
    rw [sum_eq_single (∑ i, w i • s i) (fun b _ hb => ind_neg (Ne.symm hb)) (by simp), ind_pos rfl]
  simp only [shift, sum_const, card_univ, nsmul_eq_mul] at total
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact total)

/-- Uniform shares with nonzero weights are spread to `1/|V|`. -/
theorem uniform_spread {ι Ω Str St V F : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    {P : Scheme ι Ω Str St V} {w : ι → F} (hw : ∀ i, w i ≠ 0) (h : P.UniformShares) :
    P.Spread w (Fintype.card V : ℝ≥0)⁻¹ := fun A ⟨i₀, hi₀⟩ hAu v => by
  have := congrArg (fun p => mean p fun s : A → V => ind (∑ i : A, w i • s i = v)) (h A hAu)
  simp only [mean_map'] at this
  have e : (((Fintype.card V : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (Fintype.card V : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero), ENNReal.coe_natCast]
  simp only [← sum_coe_sort A]
  rw [e]
  refine (this.trans ?_).le
  convert sum_unif (V := V) (fun i : A => w i) ⟨i₀, hi₀⟩ (hw i₀) v

end LowerBounds.Certificates
