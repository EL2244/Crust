import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.Subgaussian
import Ml87.Glaze.Common.Ladder.Proof.Each
import Ml87.Glaze.Common.Hops.Proof.Basic
-- Lemmas of `Common/Tools` and `Common/Ladder` that the copies in `Ml87/Glaze/Common` leave out.
/-! # Tools -/
noncomputable section
namespace Glaze.Game.Joined
open Common Common.Gauss Common.Subgaussian Common.Ladder Classical Real Finset Function
open scoped ENNReal
variable {β : Type} {m n : ℕ}
theorem tsum_option (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' z, f (some z) := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none, ← (Option.some_injective β).tsum_eq]
  · simp
  · rintro (_ | z) h
    · simp at h
    · exact ⟨z, rfl⟩

theorem tsum_gauss_class {s : ℝ} (hs : s ≠ 0) (u : ℝ) {m : ℤ} (hm : m ≠ 0) (x : ℤ) :
    ∑' k : ℤ, gauss s u (x + m * k) = .ofReal (theta (s / m) ((u - x) / m) / theta s u) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : ∀ k : ℤ, rho s (((x + m * k : ℤ) : ℝ) - u) = rho (s / m) (k - (u - x) / m) := fun k => by
    rw [← rho_mul hm']; congr 1; push_cast; field_simp; ring
  simp only [gauss_apply hs, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (rho_pos _ _).le (theta_pos' hs u).le)
    ((summable_rho' (div_ne_zero hs hm') _).div_const _), tsum_div_const]
  rfl

/-- `θ_s(0)/s` falls as the width grows. -/
theorem theta_zero_scale {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') : theta s' 0 / theta s 0 ≤ s' / s := by
  have hs' : 0 < s' := hs.trans_le h
  rw [theta_zero_eq hs, theta_zero_eq hs', div_le_div_iff₀ (by have := delta_nonneg s; positivity) hs]
  have := delta_antitone hs h
  calc s' * √(2 * π) * (1 + delta s') * s ≤ s' * √(2 * π) * (1 + delta s) * s := by gcongr
    _ = _ := by ring

/-- The generating function of the square: at most `(1 - 2 l s²)^(-1/2)`. -/
theorem mgf_square {s l : ℝ} (hs : 0 < s) (hl : 0 ≤ l) (h : 2 * l * s ^ 2 < 1) :
    mean (gauss s) (fun x => .ofReal (exp (l * (x : ℝ) ^ 2))) ≤ .ofReal (√(1 - 2 * l * s ^ 2))⁻¹ := by
  have h0 : 0 < 1 - 2 * l * s ^ 2 := by linarith
  have hr : 0 < √(1 - 2 * l * s ^ 2) := sqrt_pos.2 h0
  have hr1 : √(1 - 2 * l * s ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith [mul_nonneg hl (sq_nonneg s)])
  have hs' : 0 < s / √(1 - 2 * l * s ^ 2) := div_pos hs hr
  rw [mean_exp_eq hs.ne' hs'.ne' 0 0 0 _ fun x => by rw [div_pow, sq_sqrt h0.le]; field_simp; ring, exp_zero, one_mul]
  refine ENNReal.ofReal_le_ofReal ((theta_zero_scale hs ((le_div_iff₀ hr).2 (by nlinarith))).trans_eq ?_)
  field_simp

/-- The tail of the squared Euclidean norm, for each `l` with `2 l s² < 1`. -/
theorem square_tail {s l : ℝ} (hs : 0 < s) (hl : 0 ≤ l) (h : 2 * l * s ^ 2 < 1) (T : ℝ) :
    mean (each m fun _ => gauss s) (fun x => ind (T ≤ ∑ i, (x i : ℝ) ^ 2)) ≤
      .ofReal (exp (-(l * T)) * (√(1 - 2 * l * s ^ 2))⁻¹ ^ m) := by
  have hr : 0 < (√(1 - 2 * l * s ^ 2))⁻¹ := inv_pos.2 (sqrt_pos.2 (by linarith))
  have e : ∀ x : Fin m → ℤ, ENNReal.ofReal (exp (l * ∑ i, (x i : ℝ) ^ 2)) = ∏ i, .ofReal (exp (l * (x i : ℝ) ^ 2)) :=
    fun x => by rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
  refine (chernoff _ (fun x : Fin m → ℤ => ∑ i, (x i : ℝ) ^ 2) hl (K := log ((√(1 - 2 * l * s ^ 2))⁻¹ ^ m)) ?_).trans_eq ?_
  · simp only [e]
    rw [mean_each_prod (fun _ => gauss s) fun _ x => .ofReal (exp (l * (x : ℝ) ^ 2)), exp_log (pow_pos hr m),
      ENNReal.ofReal_pow hr.le]
    exact (prod_le_prod' fun i _ => mgf_square hs hl h).trans_eq (by simp)
  · rw [sub_eq_neg_add, exp_add, exp_log (pow_pos hr m)]

/-- Banaszczyk's bound: `P[‖x‖₂ ≥ k s √m] ≤ (k exp((1 - k²)/2))^m` for `k ≥ 1`. -/
theorem norm_tail {s k : ℝ} (hs : 0 < s) (hk : 1 ≤ k) :
    mean (each m fun _ => gauss s) (fun x => ind (k ^ 2 * s ^ 2 * m ≤ ∑ i, (x i : ℝ) ^ 2)) ≤
      .ofReal ((k * exp ((1 - k ^ 2) / 2)) ^ m) := by
  have hk0 : 0 < k := by linarith
  have h1 : 1 / k ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have e : 2 * ((1 - 1 / k ^ 2) / (2 * s ^ 2)) * s ^ 2 = 1 - 1 / k ^ 2 := by field_simp
  refine (square_tail hs (l := (1 - 1 / k ^ 2) / (2 * s ^ 2)) (div_nonneg (by linarith) (by positivity))
    (by rw [e]; have : 0 < 1 / k ^ 2 := by positivity
        linarith) _).trans_eq ?_
  rw [e, sub_sub_cancel, one_div, sqrt_inv, inv_inv, sqrt_sq hk0.le, mul_pow (k), ← exp_nat_mul, mul_comm]
  congr 3; field_simp; ring

/-- One coordinate may be drawn apart from the others. -/
theorem Ladder.each_update (p : Fin n → PMF β) (g : Fin n) (κ : PMF β) :
    each n (update p g κ) = κ.bind fun x => (each n p).map (update · g x) := by
  induction n with
  | zero => exact g.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) g
    · rw [each_succ', update_self]
      refine congrArg _ (funext fun x => ?_)
      rw [each_succ', PMF.map_bind]
      simp only [PMF.map_comp]
      have : ∀ a : β, (fun v : Fin (n + 1) → β => update v 0 x) ∘ Fin.cons (α := fun _ => β) a =
          Fin.cons (α := fun _ => β) x := fun a => by
        funext v; exact Fin.update_cons_zero (α := fun _ => β) a v x
      simp only [this, PMF.bind_const]
      simp only [update_of_ne (Fin.succ_ne_zero _)]
    · rw [each_succ', update_of_ne (Fin.succ_ne_zero j).symm]
      have : (fun i => update p j.succ κ i.succ) = update (fun i => p i.succ) j κ := by
        funext i; by_cases h : i = j
        · subst h; simp
        · rw [update_of_ne h, update_of_ne (by simpa using h)]
      rw [this, ih]
      simp only [each_succ', PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun x => congrArg _ (funext fun a => ?_))
      congr 1; funext v; exact (Fin.cons_update _ _ _ _)
theorem Ladder.each_resample (p : Fin n → PMF β) (g : Fin n) : each n p = (p g).bind fun x => (each n p).map (update · g x) := by
  rw [← Ladder.each_update, update_eq_self]
theorem Ladder.each_update_pure (p : Fin n → PMF β) (g : Fin n) (x : β) :
    each n (update p g (pure x)) = (each n p).map (update · g x) := by
  rw [Ladder.each_update, pmf_pure, PMF.pure_bind]
theorem mgf_linear {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (v : Fin m → ℝ) (l : ℝ) :
    mean (each m fun i => gauss (s i)) (fun x => .ofReal (exp (l * ∑ i, v i * x i))) ≤
      .ofReal (exp (l ^ 2 * (∑ i, v i ^ 2 * s i ^ 2) / 2)) := by
  have e : ∀ x : Fin m → ℤ, ENNReal.ofReal (exp (l * ∑ i, v i * x i)) = ∏ i, .ofReal (exp (l * v i * x i)) := fun x => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
    simp only [mul_assoc]
  simp only [e]
  rw [mean_each_prod (fun i => gauss (s i)) fun i x => .ofReal (exp (l * v i * x)), mul_sum, sum_div, exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
  exact prod_le_prod' fun i _ => (mgf_le (hs i) _).trans_eq (by congr 2; ring)
theorem each_gauss_apply {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (x : Fin m → ℤ) :
    (each m fun i => gauss (s i) (u i)) x = .ofReal (rexp (-∑ i, ((x i : ℝ) - u i) ^ 2 / (2 * s i ^ 2)) / ∏ i, theta (s i) (u i)) := by
  rw [each_apply]
  simp only [gauss_apply (hs _)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (rho_pos _ _).le (theta_pos' (hs i) _).le, prod_div_distrib, ← sum_neg_distrib, exp_sum]
  simp only [rho, neg_div]
theorem Ladder.each_bind {α : Type} (p : Fin n → PMF α) (f : Fin n → α → PMF β) :
    each n (fun i => (p i).bind (f i)) = (each n p).bind fun v => each n fun i => f i (v i) := by
  induction n with
  | zero => simp only [each, pmf_pure, PMF.pure_bind]
  | succ n ih =>
    simp only [each_succ', ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
section
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}
theorem _root_.Common.Env.pr_le_one (E : Env Q R) (p : Prog Q R Prop) : E.Pr p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
theorem _root_.Common.Hop.calls_call (x : Q) (h : (c x).toNat ≤ n) : Law.Calls c (call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem _root_.Common.Hop.calls_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} {k : ℕ} (h : Law.Calls c p n)
    (hr : ∀ x, Law.Calls c' (r x) (k * (c x).toNat)) : Law.Calls c' (p.via r) (k * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    refine Hop.calls_le (p := r x) (hr x) (fun y => ih y (h.2 y)) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]
theorem _root_.Common.Hop.calls_ite {p p' : Prog Q R α} {b : Prop} [Decidable b] (h : Law.Calls c p n) (h' : Law.Calls c p' n) :
    Law.Calls c (if b then p else p') n := by split_ifs <;> assumption
end

end Glaze.Game.Joined
