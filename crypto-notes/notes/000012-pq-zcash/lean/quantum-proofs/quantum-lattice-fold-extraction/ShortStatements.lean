import LatticeFold.NormalForm
/-! The statements on short preimages. The games and the reduction are defined in LatticeFold/ShortGame.lean. -/
open scoped Real
open Finset Matrix QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E F K X Lb : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype K] [Fintype X]
  {G : K → Type} [∀ κ, NormedAddCommGroup (G κ)] [∀ κ, InnerProductSpace ℂ (G κ)] [∀ κ, FiniteDimensional ℂ (G κ)]
  {p : ℕ} [NeZero p] {ν μ : Type} [Fintype ν] [Fintype μ] {σ β : ℝ}

/-- Short preimages collapse, for any distribution of keys, of matrices and of secrets. -/
theorem short_collapse (r : Reading X Lb ν μ p) {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (k1 : ∑ κ, wK κ = 1)
    (B : K → Matrix ν μ (ZMod p)) {wS : (ν → ZMod p) → ℝ} (s0 : ∀ s, 0 ≤ wS s) (s1 : ∑ s, wS s = 1) (hσ : 1 ≤ σ)
    (hβ : β ≤ p / 8) {V : K → Lb → X → Prop} (hV : ∀ κ l m, V κ l m → r.Short (B κ) β l m)
    {g : ∀ κ, Game E (G κ) X Lb} (hg : ∀ κ, Fair (g κ)) {ψ : E} (n : ‖ψ‖ = 1) :
    gap wK V g ψ ≤ lweAdv wK B wS σ (r.red σ β V g ψ) / xi p σ β ^ 2 + 4 * Fintype.card μ * Real.exp (-(π ^ 2 * σ ^ 2)) :=
  short_core r k0 k1 B s0 s1 hσ hβ hV hg n

/-- The reduction is a test: on valid values the two outcomes of its steps have total weight at most 1, and its output
is a probability. -/
theorem reduction_is_test (r : Reading X Lb ν μ p) {V : K → Lb → X → Prop} (hV : ∀ κ l m, V κ l m → ‖r.y l m‖ ≤ β)
    {g : ∀ κ, Game E (G κ) X Lb} (hg : ∀ κ, Fair (g κ)) {ψ : E} (n : ‖ψ‖ = 1) (κ u) :
    (∀ e l m, V κ l m → ‖r.amp σ β u e false l m‖ ^ 2 + ‖r.amp σ β u e true l m‖ ^ 2 ≤ 1) ∧
      0 ≤ r.red σ β V g ψ κ u ∧ r.red σ β V g ψ κ u ≤ 1 :=
  ⟨fun e l m h => amp_sq r u e l m (hV κ l m h), red_test r hV hg n κ u⟩

/-- Collisions: a finder's chance is twice the gap of the adversary made from it. -/
theorem clash_gap {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (V : K → Lb → X → Prop) {c : K → Prog E ℂ (Lb × X × X)}
    (hc : ∀ κ ψ, (c κ).wt ψ ≤ ‖ψ‖ ^ 2) (ψ : E) : (∀ κ, Fair (clashGame (V κ) (c κ))) ∧
    mean wK (fun κ => (c κ).pr (Clash (V κ)) ψ) = 2 * gap wK V (fun κ => clashGame (V κ) (c κ)) ψ := by
  refine ⟨fun κ => clash_fair _ (hc κ), ?_⟩
  have nn : 0 ≤ mean wK fun κ => (c κ).pr (Clash (V κ)) ψ := sum_nonneg fun κ _ =>
    mul_nonneg (k0 κ) (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
  simp only [gap, (clash_diff _ _ _).1, (clash_diff _ _ _).2, sub_half]
  simp only [div_eq_inv_mul, mean_mul]
  rw [abs_of_nonneg (by positivity)]; ring

/-- For [A | I] with a uniform secret, the advantage of a test D is that of widen A D against LWE for A in normal form. -/
theorem normal_form (wK : K → ℝ) (A : K → Matrix ν μ (ZMod p)) (D : K → (μ ⊕ ν → ZMod p) → ℝ) :
    lweAdv wK (fun κ => fromCols (A κ) 1) (flat _) σ D = lweAdv wK A (prodw (chiMod σ)) σ (widen A D) := by
  rw [lweAdv, lweAdv, (normal_core wK A D).1, (normal_core (σ := σ) wK A D).2]

/-- The width σ = p√(ln 2)/(2πβ) gives ξ = 1/2, a loss of 4. -/
theorem loss_four (β0 : 0 < β) : xi p (p * √(Real.log 2) / (2 * π * β)) β ^ 2 = 1 / 4 := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have := Real.pi_pos
  rw [xi, div_pow, mul_pow, Real.sq_sqrt (Real.log_nonneg one_le_two),
    show 4 * π ^ 2 * (p ^ 2 * Real.log 2 / (2 * π * β) ^ 2) * β ^ 2 / p ^ 2 = Real.log 2 by field_simp; ring,
    Real.exp_neg, Real.exp_log two_pos]; norm_num

/-- For responses in both parameter sets, that width meets the hypotheses and the additive term is below 2⁻¹²⁸. -/
theorem response_parameters (β0 : 0 < β) (β1 : β ≤ 2 ^ 24) {M : ℕ} (hM : M ≤ 64 * (340 + 149 + 56))
    (hσ : σ = (67694954581 : ℕ) * √(Real.log 2) / (2 * π * β)) :
    1 ≤ σ ∧ β ≤ (67694954581 : ℕ) / 8 ∧ 4 * M * Real.exp (-(π ^ 2 * σ ^ 2)) ≤ 1 / 2 ^ 128 := by
  have π3 := Real.pi_gt_three
  have a : 1 / 2 ≤ √(Real.log 2) := Real.le_sqrt_of_sq_le (by linarith [Real.log_two_gt_d9])
  have b : 4 ≤ σ := by
    rw [hσ, le_div_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_le_four]
  refine ⟨by linarith, by push_cast; linarith, ?_⟩
  have c : Real.exp (-(π ^ 2 * σ ^ 2)) ≤ 1 / 2.7 ^ 144 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_left₀ (by norm_num)
      (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) _) ?_)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
    nlinarith [mul_le_mul (show 9 ≤ π ^ 2 by nlinarith) (show 16 ≤ σ ^ 2 by nlinarith) (by norm_num) (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hM) (by norm_num)) c (by positivity) (by positivity)).trans ?_
  norm_num

/-- The noise is a distribution, symmetric about 0, with the stated ratios. -/
theorem noise_pinned (σ0 : 0 < σ) : HasSum (chi σ) 1 ∧ (∀ j, chi σ j = chi σ 0 * Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2))) ∧
    ∑ r : ZMod p, chiMod σ r = 1 ∧ ∀ f : ZMod p → ℂ, ∑ r, (chiMod σ r : ℂ) * f r = ∑' j : ℤ, (chi σ j : ℂ) * f j :=
  ⟨chi_sum σ0, fun j => by simp [chi, div_eq_inv_mul], chiMod_one σ0, chiMod_sum σ0⟩

/-- The game: both outputs are probabilities, invalid values give 0, a second stage that always says 1 sees the weight
of the valid values in both worlds, and labels with at most one valid value give no gap. -/
theorem game_pinned (V : Lb → X → Prop) {g : Game E F X Lb} (h : Fair g) {ψ : E} (n : ‖ψ‖ = 1) :
    ((0 ≤ world0 V g ψ ∧ world0 V g ψ ≤ 1) ∧ 0 ≤ world1 V g ψ ∧ world1 V g ψ ≤ 1) ∧
    ((∀ l m, ¬ V l m) → world0 V g ψ = 0 ∧ world1 V g ψ = 0) ∧
    ((∀ k, (g.out k).T = 1) → world0 V g ψ = world1 V g ψ ∧
      world1 V g ψ = g.ex (fun o x => ∑ m ∈ univ.filter (V o.dig), ‖o.B m x‖ ^ 2) ψ) ∧
    ((∀ l m m', V l m → V l m' → m = m') → world0 V g ψ = world1 V g ψ) := by
  refine ⟨worlds_le h n, fun z => ?_, fun t => ⟨sum_congr rfl fun k _ => ?_, sum_congr rfl fun k _ => ?_⟩,
    fun u => sum_congr rfl fun k _ => ?_⟩
  · simp [world0, world1, keep, filter_false_of_mem fun m _ => z _ m]
  · simp [t k, keep_norm (h.orth k)]
  · simp [t k]
  · rcases (univ.filter (V (g.out k).dig)).eq_empty_or_nonempty with e | ⟨m, e⟩
    · simp [keep, e]
    · have : univ.filter (V (g.out k).dig) = {m} :=
        eq_singleton_iff_unique_mem.2 ⟨e, fun m' a => u _ _ _ (mem_filter.1 a).2 (mem_filter.1 e).2⟩
      simp [keep, this]

/-- The adversary that knows the pair (false, true) of valid values. -/
def known : Unit → Game ℂ (Reg Bool ℂ) Bool Unit := fun _ => clashGame (fun _ _ => True) (Prog.one ((), false, true) 1)
theorem known_wins : Fair (known ()) ∧ gap (fun _ => 1) (fun _ _ _ => True) known 1 = 1 / 2 := by
  have := clash_gap (wK := fun _ : Unit => 1) (fun _ => zero_le_one) (fun _ (_ : Unit) (_ : Bool) => True)
    (c := fun _ => Prog.one ((), false, true) (1 : ℂ →ₗ[ℂ] ℂ)) (fun _ ψ => by simp [Prog.wt]) 1
  refine ⟨this.1 (), ?_⟩
  have e := this.2
  simp only [mean, Prog.pr, Prog.ex_one, Clash] at e
  norm_num at e
  exact eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans e.symm)
/-- The values 0 and a in dimension 1, with U = 0 and center 0. -/
def pairReading (ν : Type) (p : ℕ) (a : ℤ) (h : a ≠ 0) : Reading Bool Unit ν Unit p :=
  ⟨fun b _ => if b then a else 0, fun b c e => by have := congrFun e (); cases b <;> cases c <;> simp_all,
    fun _ _ => 0, fun _ _ => 0⟩
theorem small_term (hσ : 1 ≤ σ) : 4 * Fintype.card Unit * Real.exp (-(π ^ 2 * σ ^ 2)) ≤ 0.4 := by
  have π3 := Real.pi_gt_three
  have := Real.add_one_le_exp (π ^ 2 * σ ^ 2)
  have := mul_le_mul (show 9 ≤ π ^ 2 by nlinarith) (one_le_pow₀ hσ (n := 2)) zero_le_one (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; norm_num; linarith

/-- Neither half of the hypothesis on valid values can be dropped. With B = I, the values 0 and p have one image, and
the values 0 and 1 are short. In both cases the gap of a fair adversary exceeds the bound, whatever the test. -/
theorem hypotheses_needed (hσ : 1 ≤ σ) :
    (∀ m, (1 : Matrix Unit Unit (ZMod p)) *ᵥ (pairReading Unit p p (by simp [NeZero.ne p])).res m = 0) ∧
    (∀ m, ‖(pairReading Unit p 1 one_ne_zero).y () m‖ ≤ 1) ∧ Fair (known ()) ∧
    ∀ D : Unit → (Unit → ZMod p) → ℝ, lweAdv (fun _ => 1) (fun _ => (1 : Matrix Unit Unit _)) (flat _) σ D / xi p σ β ^ 2
      + 4 * Fintype.card Unit * Real.exp (-(π ^ 2 * σ ^ 2)) < gap (fun _ => 1) (fun _ _ _ => True) known 1 := by
  refine ⟨fun m => ?_, fun m => ?_, known_wins.1, fun D => ?_⟩
  · ext; cases m <;> simp [pairReading, Reading.res]
  · cases m <;> simp [pairReading, Reading.y, EuclideanSpace.norm_eq]
  · have := lweAdv_one (σ := σ) (by linarith) (fun _ : Unit => 1) D
    rw [show lweAdv _ _ _ σ D = 0 by convert this, known_wins.2, zero_div]; linarith [small_term hσ]

/-- The hypotheses hold together, and the term for LWE cannot be dropped: for a matrix with no rows, where LWE is easy,
the reduction has advantage at least ξ²/10. -/
theorem reduction_detects (hσ : 1 ≤ σ) (hp : 8 ≤ p) : xi p σ 1 ^ 2 / 10 ≤ lweAdv (fun _ => 1) (fun _ => (0 : Matrix Empty Unit _))
    (flat _) σ ((pairReading Empty p 1 one_ne_zero).red σ 1 (fun _ _ _ => True) known 1) := by
  have := short_collapse (pairReading Empty p 1 one_ne_zero) (wK := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => 0) flat_nn (flat_one _) hσ (β := 1) (by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hp)
    (V := fun _ _ _ => True) (fun _ _ m _ => ⟨Subsingleton.elim _ _, (hypotheses_needed (p := p) (β := 1) hσ).2.1 m⟩)
    (g := known) (fun _ => known_wins.1) norm_one
  rw [known_wins.2] at this
  rw [div_eq_inv_mul, ← le_div_iff₀ (show 0 < xi p σ 1 ^ 2 from pow_pos (Real.exp_pos _) 2)]
  linarith [small_term hσ]
end LatticeFold
