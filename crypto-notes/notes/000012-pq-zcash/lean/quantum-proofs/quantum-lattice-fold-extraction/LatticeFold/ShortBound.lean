import LatticeFold.ShortPreimages
import LatticeFold.Means
/-! The bound on the gap, the reduction as a test, and collisions. -/
open scoped InnerProductSpace Real ComplexConjugate
open Finset Matrix ZMod QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical
variable {E F K X Lb : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype K] [Fintype X]
  {G : K → Type} [∀ κ, NormedAddCommGroup (G κ)] [∀ κ, InnerProductSpace ℂ (G κ)] [∀ κ, FiniteDimensional ℂ (G κ)]
  {p : ℕ} [NeZero p] {ν μ : Type} [Fintype ν] [Fintype μ] {σ β : ℝ}

theorem mean_abs {α : Type} [Fintype α] {w f : α → ℝ} {c : ℝ} (w0 : ∀ a, 0 ≤ w a) (w1 : ∑ a, w a = 1)
    (h : ∀ a, |f a| ≤ c) : |mean w f| ≤ c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun a => w a * c) fun a _ => by
    rw [abs_mul, abs_of_nonneg (w0 a)]; exact mul_le_mul_of_nonneg_left (h a) (w0 a)).trans_eq (by rw [← sum_mul, w1, one_mul]))
theorem mean_sub {α : Type} [Fintype α] (w f g : α → ℝ) : mean w (fun a => f a - g a) = mean w f - mean w g := by
  simp only [mean, mul_sub, sum_sub_distrib]
theorem mean_const {α : Type} [Fintype α] {w : α → ℝ} (w1 : ∑ a, w a = 1) (c : ℝ) : mean w (fun _ => c) = c := by
  rw [mean, ← sum_mul, w1, one_mul]
theorem mean_ex {α γ : Type} [Fintype α] (w : α → ℝ) (g : Prog E F γ) (f : α → γ → F → ℝ) (ψ : E) :
    mean w (fun a => g.ex (f a) ψ) = g.ex (fun o x => mean w fun a => f a o x) ψ := by
  simp only [mean, ← Prog.ex_cmul, Prog.ex_sum]
theorem unif_ex {α γ : Type} [Fintype α] (g : Prog E F γ) (f : α → γ → F → ℝ) (ψ : E) :
    unif (fun a => g.ex (f a) ψ) = g.ex (fun o x => unif fun a => f a o x) ψ := by
  simp only [unif, div_eq_inv_mul, Prog.ex_cmul, Prog.ex_sum]
theorem ex_abs {γ : Type} (g : Prog E F γ) {f : γ → F → ℝ} {ψ : E} {c : ℝ} (c0 : 0 ≤ c) (wt : g.wt ψ ≤ 1)
    (h : ∀ k, |f (g.out k) (g.K k ψ)| ≤ c * ‖g.K k ψ‖ ^ 2) : |g.ex f ψ| ≤ c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h k).trans (by
    rw [← mul_sum]; exact mul_le_of_le_one_right c0 wt))

theorem worlds_le {V : Lb → X → Prop} {g : Game E F X Lb} (h : Fair g) {ψ : E} (n : ‖ψ‖ = 1) :
    (0 ≤ world0 V g ψ ∧ world0 V g ψ ≤ 1) ∧ 0 ≤ world1 V g ψ ∧ world1 V g ψ ≤ 1 := by
  have wt : g.wt ψ ≤ 1 := by simpa [n] using h.wt ψ
  refine ⟨⟨sum_nonneg fun k _ => (h.pos k).nonneg _, (Prog.ex_mono _ _ fun k => ?_).trans wt⟩,
    sum_nonneg fun k _ => sum_nonneg fun _ _ => (h.pos k).nonneg _, (Prog.ex_mono _ _ fun k => ?_).trans wt⟩
  · exact (h.le k _).trans ((ev_one _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (keep_le (h.orth k) (by simp) _) 2))
  · exact (sum_le_sum fun m _ => (h.le k _).trans_eq (ev_one _)).trans ((h.orth k).sum_le _ _)

theorem err_le {ι : ℝ} (i0 : 0 ≤ ι) {M : ℕ} (h : 4 * M * ι ≤ 1) : (1 + 2.45 * ι) ^ M - 1 ≤ 4 * M * ι := by
  have a : (1 + 2.45 * ι) ^ M ≤ Real.exp (M * (2.45 * ι)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2.45 * ι)]) M
  have x0 : 0 ≤ M * ι := by positivity
  have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := M * (2.45 * ι)) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  nlinarith

theorem short_core (r : Reading X Lb ν μ p) {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (k1 : ∑ κ, wK κ = 1)
    (B : K → Matrix ν μ (ZMod p)) {wS : (ν → ZMod p) → ℝ} (s0 : ∀ s, 0 ≤ wS s) (s1 : ∑ s, wS s = 1) (hσ : 1 ≤ σ)
    (hβ : β ≤ p / 8) {V : K → Lb → X → Prop} (hV : ∀ κ l m, V κ l m → r.Short (B κ) β l m)
    {g : ∀ κ, Game E (G κ) X Lb} (hg : ∀ κ, Fair (g κ)) {ψ : E} (n : ‖ψ‖ = 1) :
    gap wK V g ψ ≤ lweAdv wK B wS σ (r.red σ β V g ψ) / xi p σ β ^ 2 + 4 * Fintype.card μ * Real.exp (-(π ^ 2 * σ ^ 2)) := by
  have ξ0 : 0 < xi p σ β ^ 2 := pow_pos (Real.exp_pos _) 2
  have a0 : 0 ≤ lweAdv wK B wS σ (r.red σ β V g ψ) / xi p σ β ^ 2 := div_nonneg (abs_nonneg _) ξ0.le
  rcases le_total (4 * Fintype.card μ * Real.exp (-(π ^ 2 * σ ^ 2))) 1 with c | c; swap
  · refine (mean_abs k0 k1 fun κ => ?_).trans (c.trans (le_add_of_nonneg_left a0))
    have := worlds_le (V := V κ) (hg κ) n
    exact abs_le.2 ⟨by linarith [this.1.1, this.2.2], by linarith [this.1.2, this.2.1]⟩
  have e := err_le (Real.exp_pos _).le c
  generalize 4 * Fintype.card μ * Real.exp (-(π ^ 2 * σ ^ 2)) = η at *
  have η0 : 0 ≤ η := le_trans (sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))) e
  have key : |mean wK fun κ => (mean wS (fun s => mean (prodw (chiMod σ)) fun ε => r.red σ β V g ψ κ ((B κ)ᵀ *ᵥ s + ε))
      - unif (r.red σ β V g ψ κ)) - xi p σ β ^ 2 * (world0 (V κ) (g κ) ψ - world1 (V κ) (g κ) ψ)| ≤ xi p σ β ^ 2 * η := by
    refine mean_abs k0 k1 fun κ => ?_
    rw [sub_sub, ← mean_const s1 (_ + _), ← mean_sub]
    refine mean_abs s0 s1 fun s => ?_
    have u := unif_ex (g κ) (fun u o x => r.step σ β (V κ) o x u) ψ
    have v := mean_ex (prodw (chiMod (p := p) σ)) (g κ) (fun ε o x => r.step σ β (V κ) o x ((B κ)ᵀ *ᵥ s + ε)) ψ
    refine le_of_eq_of_le (congrArg abs (congrArg₂ _ v (congrArg₂ _ u rfl))) ?_
    rw [world0, world1, ← Prog.ex_minus, ← Prog.ex_cmul, ← Prog.ex_plus, ← Prog.ex_minus]
    refine ex_abs _ (by positivity) (by simpa [n] using (hg κ).wt ψ) fun k => ?_
    have a := r.step_real hσ hβ (hV κ _) ((hg κ).orth k) ((hg κ).pos k) ((hg κ).le k) ((g κ).K k ψ) s
    rw [show (fun a => r.step σ β (V κ) ((g κ).out k) ((g κ).K k ψ) a) = r.step σ β (V κ) ((g κ).out k) ((g κ).K k ψ) from rfl,
      r.step_unif hβ (fun m h => (hV κ _ m h).2) ((hg κ).orth k), mul_assoc]
    refine le_of_eq_of_le (congrArg abs (by ring)) (a.trans ?_)
    gcongr
  rw [mean_sub, mean_sub, mean_mul] at key
  rw [div_add' _ _ _ ξ0.ne', le_div_iff₀ ξ0, gap, ← abs_of_pos ξ0, ← abs_mul, abs_of_pos ξ0, mul_comm, mul_comm η]
  have := abs_sub_abs_le_abs_sub (xi p σ β ^ 2 * mean wK fun κ => world0 (V κ) (g κ) ψ - world1 (V κ) (g κ) ψ)
    (lweReal wK B wS σ (r.red σ β V g ψ) - lweUnif wK (r.red σ β V g ψ))
  rw [abs_sub_comm _ (_ - _)] at this
  exact (sub_le_iff_le_add'.1 this).trans (add_le_add le_rfl key)

theorem amp_sq (r : Reading X Lb ν μ p) (u e l m) (h : ‖r.y l m‖ ≤ β) :
    ‖r.amp σ β u e false l m‖ ^ 2 + ‖r.amp σ β u e true l m‖ ^ 2 ≤ 1 := by
  have f : xi p σ β / damp p σ (r.y l m) ^ 2 ≤ 1 := by
    rw [xi, damp, div_le_one (by positivity), ← Real.exp_nat_mul, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (show 0 ≤ 4 * π ^ 2 * σ ^ 2 by positivity)) (show (0 : ℝ) ≤ p ^ 2 by positivity)
    push_cast; linear_combination this
  have f0 : 0 ≤ xi p σ β / damp p σ (r.y l m) ^ 2 := div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  simp only [Reading.amp, if_true, Bool.false_eq_true, if_false, norm_mul, AddChar.norm_apply, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs, mul_pow, sq_abs, one_mul, mul_one, one_pow, ← mul_add, Real.cos_sq_add_sin_sq]
  exact pow_le_one₀ f0 f
theorem red_test (r : Reading X Lb ν μ p) {V : K → Lb → X → Prop} (hV : ∀ κ l m, V κ l m → ‖r.y l m‖ ≤ β)
    {g : ∀ κ, Game E (G κ) X Lb} (hg : ∀ κ, Fair (g κ)) {ψ : E} (n : ‖ψ‖ = 1) (κ u) :
    0 ≤ r.red σ β V g ψ κ u ∧ r.red σ β V g ψ κ u ≤ 1 := by
  have h := hg κ
  have nn : ∀ k v, 0 ≤ ev (1 - ((g κ).out k).T) v := fun k v => by rw [ev_sub]; exact sub_nonneg.2 (h.le k v)
  refine ⟨sum_nonneg fun k _ => MeasureTheory.integral_nonneg fun e => add_nonneg ((h.pos k).nonneg _) (nn _ _),
    (Prog.ex_mono _ _ fun k => ?_).trans (show (g κ).wt ψ ≤ 1 by simpa [n] using h.wt ψ)⟩
  refine (MeasureTheory.integral_mono_of_nonneg (.of_forall fun e => add_nonneg ((h.pos k).nonneg _) (nn _ _))
    (MeasureTheory.integrable_const (‖(g κ).K k ψ‖ ^ 2)) (.of_forall fun e => ?_)).trans_eq (by simp)
  refine (add_le_add ((h.le k _).trans_eq (ev_one _)) ((ev_sub _ _ _).trans_le
    ((sub_le_self _ ((h.pos k).nonneg _)).trans_eq (ev_one _)))).trans ?_
  rw [keep_norm (h.orth k), keep_norm (h.orth k), ← sum_add_distrib]
  exact (sum_le_sum fun m a => by
    rw [← add_mul]; exact mul_le_of_le_one_left (sq_nonneg _) (amp_sq r _ _ _ _ (hV κ _ m (mem_filter.1 a).2))).trans
    ((h.orth k).sum_le _ _)

theorem both_ap (a b : X) (z : ℂ) (m : X) : both a b z m = if m = a ∨ m = b then z * ((√2)⁻¹ : ℝ) else 0 := by
  simp [both]
theorem two_sum {M : Type} [AddCommMonoid M] {a b : X} (ne : a ≠ b) (s : Finset X) (ha : a ∈ s) (hb : b ∈ s) (f : X → M)
    (z : ∀ m, m ≠ a → m ≠ b → f m = 0) : ∑ m ∈ s, f m = f a + f b :=
  sum_eq_add_of_mem a b ha hb ne fun m _ k => z m k.1 k.2
theorem half_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
theorem both_ev (a b : X) (y : Reg X ℂ) : ev (both a b ∘ₗ (both a b)†) y
    = 1 / 2 * ‖∑ m, if m = a ∨ m = b then y m else 0‖ ^ 2 := by
  have : (both a b)† y = ((√2)⁻¹ : ℝ) * ∑ m, if m = a ∨ m = b then y m else 0 := by
    have := LinearMap.adjoint_inner_right (both a b) 1 y
    rw [PiLp.inner_apply] at this
    simp only [both_ap, RCLike.inner_apply, map_one, mul_one, one_mul] at this
    rw [this, mul_sum]
    exact sum_congr rfl fun m _ => by split_ifs <;> simp [mul_comm]
  rw [ev_gram, this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, half_sq]
theorem both_norm {a b : X} (ne : a ≠ b) (z : ℂ) : ‖both a b z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [reg_norm, two_sum ne _ (mem_univ _) (mem_univ _) _ fun m p q => by simp [both_ap, p, q]]
  simp only [both_ap, true_or, or_true, if_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, half_sq]
  ring
theorem clash_fair (V : Lb → X → Prop) {c : Prog E ℂ (Lb × X × X)} (h : ∀ ψ, c.wt ψ ≤ ‖ψ‖ ^ 2) : Fair (clashGame V c) := by
  refine ⟨fun ψ => ?_, fun k => pj_orth fun _ _ _ x y => x.symm.trans y, fun k => Pos.gram _, fun k y => ?_⟩
  · rw [Prog.wt, clashGame, Prog.ex_bind]
    refine (Prog.ex_mono _ _ fun k => ?_).trans (h ψ)
    rw [Prog.ex_one]; split_ifs with g
    · exact (both_norm g.1 _).le
    · simp
  · show ev (both (c.out k.1).2.1 (c.out k.1).2.2 ∘ₗ _) y ≤ _
    generalize (c.out k.1).2.1 = a; generalize (c.out k.1).2.2 = b
    rw [both_ev, ev_one, reg_norm y]
    by_cases ne : a = b
    · subst ne
      have := single_le_sum (f := fun m => ‖y m‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
      simp only [or_self, sum_ite_eq', mem_univ, if_true]; linarith [sq_nonneg ‖y a‖]
    · rw [two_sum ne _ (mem_univ _) (mem_univ _) _ fun m p q => by simp [p, q]]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {a, b}) fun _ _ _ => sq_nonneg _)
      rw [sum_pair ne]; simp only [true_or, or_true, if_true, nadd]; linarith [two_re (y a) (y b) one_pos]
theorem clash_diff (V : Lb → X → Prop) (c : Prog E ℂ (Lb × X × X)) (ψ : E) :
    world0 V (clashGame V c) ψ = c.pr (Clash V) ψ ∧ world1 V (clashGame V c) ψ = c.pr (Clash V) ψ / 2 := by
  rw [div_eq_inv_mul, Prog.pr, ← Prog.ex_cmul, world0, world1, clashGame, Prog.ex_bind, Prog.ex_bind]
  constructor <;> refine sum_congr rfl fun k _ => ?_ <;> generalize c.out k = t <;> generalize c.K k ψ = z <;>
    simp only [Prog.ex_one] <;> split_ifs with g
  · rw [keep, two_sum g.1 _ (mem_filter.2 ⟨mem_univ _, g.2.1⟩) (mem_filter.2 ⟨mem_univ _, g.2.2⟩) _ fun m p q => by
      ext b; by_cases e : b = m <;> simp [pj_ap, both_ap, e, p, q], both_ev,
      two_sum g.1 _ (mem_univ _) (mem_univ _) _ fun m p q => by simp [p, q]]
    simp only [true_or, or_true, if_true, Pi.one_apply, one_smul, PiLp.add_apply, pj_ap, both_ap, g.1, g.1.symm, if_false,
      add_zero, zero_add, ← two_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, half_sq,
      Complex.norm_ofNat]
    ring
  · simp [keep]
  · have one : ∀ a, a = t.2.1 ∨ a = t.2.2 → ev (both t.2.1 t.2.2 ∘ₗ (both t.2.1 t.2.2)†) (pj (· = a) (both t.2.1 t.2.2 z))
        = 1 / 4 * ‖z‖ ^ 2 := fun a ha => by
      rw [both_ev, sum_eq_single a (fun m _ e => by simp [pj_ap, e]) (by simp)]
      simp only [ha, if_true, pj_ap, both_ap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, half_sq]
      ring
    rw [two_sum g.1 _ (mem_filter.2 ⟨mem_univ _, g.2.1⟩) (mem_filter.2 ⟨mem_univ _, g.2.2⟩) _ fun m p q => by
      rw [show pj (· = m) (both t.2.1 t.2.2 z) = 0 by ext b; by_cases e : b = m <;> simp [pj_ap, both_ap, e, p, q]]; simp,
      one _ (.inl rfl), one _ (.inr rfl)]
    ring
  · simp
end LatticeFold
