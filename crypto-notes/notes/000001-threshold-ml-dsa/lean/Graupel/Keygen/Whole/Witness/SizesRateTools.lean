import Graupel.Keygen.Whole.Proof.Laws.TailMatrix
import Graupel.Keygen.Whole.Proof.Laws.ErrorsTools
import Graupel.Keygen.Whole.Proof.Laws.TailProducts
import Common.Tools.GaussTail
/-! # Key generation: tails of sums of independent subgaussian values -/
noncomputable section
namespace Graupel.Keygen.Whole.Rate
open Classical Finset Real Common Common.Subgaussian
open Checks (Bits)
open scoped ENNReal
variable {X Y ι κ : Type} [Fintype ι] [Fintype κ] {p : PMF X} {q : PMF Y} {v w : ℝ} {φ : X → ι → ℝ} {g : X → ℝ}

/-! ## Proxies -/
theorem proxy_mono (h : Proxy p φ v) (hv : v ≤ w) : Proxy p φ w := fun a =>
  (h a).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    gcongr)))
theorem proxy1_mono (h : Proxy1 p g v) (hv : v ≤ w) : Proxy1 p g w := fun l =>
  (h l).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by gcongr)))
theorem proxy1_mul (h : Proxy1 p g v) (c : ℝ) : Proxy1 p (fun x => c * g x) (c ^ 2 * v) := fun l => by
  have := h (l * c)
  simp only [mul_assoc] at this
  rwa [show c ^ 2 * v * l ^ 2 = v * (l * c) ^ 2 by ring]
/-- A linear form in a vector. -/
theorem proxy_form (h : Proxy p φ v) (a : ι → ℝ) : Proxy1 p (fun x => ∑ i, a i * φ x i) (v * ∑ i, a i ^ 2) := fun l => by
  have := h fun i => l * a i
  simp only [mul_assoc, mul_pow, ← mul_sum] at this
  rwa [mul_assoc, mul_comm _ (l ^ 2)]
theorem proxy_of_forms (h : ∀ a : ι → ℝ, Proxy1 p (fun x => ∑ i, a i * φ x i) (v * ∑ i, a i ^ 2)) : Proxy p φ v := fun a => by
  simpa only [one_mul, one_pow, mul_one] using h a 1
theorem proxy_at (h : Proxy p φ v) (i : ι) : Proxy1 p (fun x => φ x i) v := by
  simpa [Pi.single_apply] using proxy_form h (Pi.single i 1)
theorem proxy_mul (h : Proxy p φ v) (c : ℝ) : Proxy p (fun x i => c * φ x i) (c ^ 2 * v) := proxy_of_forms fun a => by
  have := proxy1_mul (proxy_form h a) c
  simp only [mul_sum, mul_left_comm c] at this
  simpa only [mul_sum, mul_assoc] using this
/-- Independent coordinates. -/
theorem proxy_indep {β : Type} {p : ι → PMF β} {f : ι → β → ℝ} (h : ∀ i, Proxy1 (p i) (f i) v) :
    Proxy (indep p) (fun x i => f i (x i)) v := fun a => by
  simp only [PerGroup.indep_eq_pi, ofReal_exp_sum]
  rw [mean_pi_prod p fun i b => .ofReal (exp (a i * f i b)), mul_sum, sum_div, ofReal_exp_sum]
  exact prod_le_prod' fun i _ => h i (a i)
theorem proxy_gaussVec {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hv : ∀ i, s i ^ 2 ≤ v) : Proxy (gaussVec s) (fun z i => (z i : ℝ)) v :=
  proxy_indep (f := fun _ (z : ℤ) => (z : ℝ)) fun i => proxy1_mono (proxy_gauss (hs i)) (hv i)
theorem proxy_scaled {s : ι → ℝ} (hs : ∀ i, 0 < s i) : Proxy (gaussVec s) (fun z i => (s i)⁻¹ * z i) 1 :=
  proxy_indep (f := fun i (z : ℤ) => (s i)⁻¹ * (z : ℝ)) fun i => proxy1_mono (proxy1_mul (proxy_gauss (hs i)) _) (by
    rw [← mul_pow, inv_mul_cancel₀ (hs i).ne', one_pow])
/-- The sum of the values of some of the draws. -/
theorem proxy1_sum (h : Proxy1 p g v) (U : Finset κ) : Proxy1 (indep fun _ : κ => p) (fun y => ∑ i ∈ U, g (y i)) (#U * v) := fun l => by
  have e (y : κ → X) : ENNReal.ofReal (exp (l * ∑ i ∈ U, g (y i))) = ∏ i, if i ∈ U then .ofReal (exp (l * g (y i))) else 1 := by
    rw [mul_sum, ofReal_exp_sum, prod_ite_mem, univ_inter]
  simp only [e, PerGroup.indep_eq_pi]
  rw [mean_pi_prod (fun _ => p) fun i b => if i ∈ U then .ofReal (exp (l * g b)) else 1,
    show (#U : ℝ) * v * l ^ 2 / 2 = ∑ _i ∈ U, v * l ^ 2 / 2 by rw [sum_const, nsmul_eq_mul]; ring, ofReal_exp_sum,
    ← univ_inter U, ← prod_ite_mem, univ_inter]
  refine prod_le_prod' fun i _ => ?_
  split_ifs
  exacts [h l, (mean_const ..).le]
theorem proxy_sum (h : Proxy p φ v) (U : Finset κ) :
    Proxy (indep fun _ : κ => p) (fun y k => ∑ i ∈ U, φ (y i) k) (#U * v) := proxy_of_forms fun a => by
  have := proxy1_sum (proxy_form h a) U
  simp only [mul_sum]
  simp only [sum_comm (s := univ) (t := U)]
  simpa only [mul_sum, mul_assoc] using this
theorem mean_at {β : Type} (p : ι → PMF β) (i : ι) (G : β → ℝ≥0∞) : mean (indep p) (fun y => G (y i)) = mean (p i) G := by
  simpa only [mul_one, mean_const, ← PerGroup.indep_eq_pi] using mean_pi_apart p i G (fun _ => 1) fun _ _ => rfl
theorem proxy_add {ψ : Y → ι → ℝ} (h : Proxy p φ v) (h' : Proxy q ψ w) :
    Proxy (p.bind fun x => q.map (x, ·)) (fun z i => φ z.1 i + ψ z.2 i) (v + w) := fun a => by
  simp only [mean_bind, mean_map, mul_add, sum_add_distrib, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul,
    mean_mul_const, add_mul, add_div]
  exact mul_le_mul' (h a) (h' a)

/-! ## A part of a draw is drawn again -/
def Again (p : PMF X) (mix : X → X → X) : Prop := ∀ G, mean p G = mean p fun x => mean p fun y => G (mix x y)
variable {mix : X → X → X}
theorem Again.indep (h : Again p mix) : Again (indep fun _ : κ => p) fun x y i => mix (x i) (y i) := fun G => by
  have e : p = p.bind fun x => p.map (mix x) := ext_mean fun G => by rw [h G, mean_bind]; simp only [mean_map]
  conv_lhs => rw [e]
  simp only [PerGroup.indep_eq_pi, pi_bind, pi_map, mean_bind, mean_map]
theorem Again.proxy1 (h : Again p mix) {g₁ g₂ : X → ℝ} (h₁ : Proxy1 p g₁ v) (h₂ : Proxy1 p g₂ w)
    (e : ∀ x y, g (mix x y) = g₁ x + g₂ y) : Proxy1 p g (v + w) := fun l => by
  rw [h]
  simp only [e, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul, mean_mul_const, add_mul, add_div]
  exact mul_le_mul' (h₁ l) (h₂ l)

/-! ## Tails -/
theorem sq_tail (h : Proxy1 p g v) (hv : 0 < v) {c : ℝ} (hc : 0 ≤ c) :
    mean p (fun x => ind (c * v < g x ^ 2)) ≤ .ofReal (2 * exp (-(c / 2))) := by
  have one {g : X → ℝ} (h : Proxy1 p g v) : mean p (fun x => ind (√(c * v) ≤ g x)) ≤ .ofReal (exp (-(c / 2))) := by
    refine (Gauss.chernoff p g (l := √(c * v) / v) (by positivity) (h _)).trans_eq (congrArg _ (congrArg _ ?_))
    have : √(c * v) ^ 2 = c * v := sq_sqrt (by positivity)
    generalize √(c * v) = s at this
    field_simp
    rw [this]; ring
  have neg : Proxy1 p (fun x => -1 * g x) v := by simpa only [neg_one_sq, one_mul] using proxy1_mul h (-1)
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le ..).trans (add_le_add (one h) (one neg)))
  have := sqrt_le_sqrt hx.le
  rw [sqrt_sq_eq_abs, le_abs] at this
  simpa only [neg_one_mul] using this
/-- The tail at ten deviations. -/
theorem abs_tail (h : Proxy1 p g v) {B : ℝ} (hB : 0 < B) (hv : 100 * v ≤ B ^ 2) :
    mean p (fun x => ind (B < |g x|)) ≤ .ofReal (1 / 2 ^ 70) := by
  have tail := sq_tail (proxy1_mono h (w := B ^ 2 / 100) (by linarith)) (by positivity) (c := 100) (by norm_num)
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) (tail.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← sq_abs (g x)]; nlinarith
  · linarith [Products.exp_le_two (x := 100 / 2) 71 (by norm_num)]
theorem len_tail [Countable X] (h : Proxy p φ v) (hv : 0 < v) {n : ℕ} (hn : Fintype.card ι = n) {y L : ℝ} (hy : 0 ≤ y)
    (hL : n * v * (1 + y) ≤ L) :
    mean p (fun x => ind (L < ∑ i, φ x i ^ 2)) ≤ .ofReal (exp (-(n * y ^ 2 / (4 * (1 + y))))) := by
  subst hn
  refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (h.len hv hy hL)
  simp only [ind, ← not_le, ite_not]
theorem projected_aux [Countable X] [Countable Y] (h : Again p mix) (hκ : Fintype.card κ = 512) {A : Y → κ → ι → ℝ}
    (hA : Proxy q (fun z (i : κ × ι) => A z i.1 i.2) (1 / 2)) {u : X → ι → ℝ} {ψ : X → κ → ℝ}
    (hψ : Proxy p ψ w) (hw : 0 < w) (eu : ∀ x y, u (mix x y) = u x) (eψ : ∀ x y, ψ (mix x y) = ψ y) {B L y : ℝ} {ε : ℝ≥0∞}
    (hu : mean p (fun x => ind (B < ∑ j, u x j ^ 2)) ≤ ε) (hy : 0 ≤ y) (hL : 512 * (B / 2 + w) * (1 + y) ≤ L) :
    mean p (fun x => mean q fun z => ind (L < ∑ r, (∑ j, A z r j * u x j + ψ x r) ^ 2)) ≤
      ε + .ofReal (exp (-(128 * y ^ 2 / (1 + y)))) := by
  refine (h _).trans_le (le_trans (mean_mono _ fun x _ => ?_)
    ((mean_add_const p (fun x => ind (B < ∑ j, u x j ^ 2)) _).trans_le (add_le_add hu le_rfl)))
  by_cases c : B < ∑ j, u x j ^ 2
  · rewrite [ind_pos c]
    exact le_add_right (mean_le_one _ fun _ => mean_ind_le_one ..)
  have pos : 0 ≤ ∑ j, u x j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have rows := MatrixTail.proxy_rows (U := fun z j r => A z r j) (MatrixTail.proxy_transpose (U := A) hA) (u x)
  have all := len_tail (proxy_mono (proxy_add hψ rows) (w := B / 2 + w) (by linarith [not_lt.1 c])) (by linarith [not_lt.1 c])
    hκ hy (L := L) (by exact_mod_cast hL)
  rewrite [ind_neg c, zero_add, show 128 * y ^ 2 / (1 + y) = (512 : ℕ) * y ^ 2 / (4 * (1 + y)) by push_cast; field_simp; ring]
  refine le_trans (le_of_eq ?_) all
  simp only [mean_bind, mean_map, eu, eψ, add_comm (ψ _ _), mul_comm (u x _)]
/-- The projection of a vector u under a mask ψ that may be drawn again, if u is short but for the chance ε. -/
theorem projected_tail [Countable X] (h : Again p mix) {n : ℕ} (hn : n ≤ 61440) {u : X → Fin n → ℝ} {ψ : X → Fin 512 → ℝ}
    (hψ : Proxy p ψ w) (hw : 0 < w) (eu : ∀ x y, u (mix x y) = u x) (eψ : ∀ x y, ψ (mix x y) = ψ y) {B L y : ℝ} {ε : ℝ≥0∞}
    (hu : mean p (fun x => ind (B < ∑ j, u x j ^ 2)) ≤ ε) (hy : 0 ≤ y) (hL : 512 * (B / 2 + w) * (1 + y) ≤ L) :
    mean p (fun x => mean (unif Bits) fun bits => ind (L < ∑ r, (∑ j : Fin n, entry bits r j * u x j + ψ x r) ^ 2)) ≤
      ε + .ofReal (exp (-(128 * y ^ 2 / (1 + y)))) :=
  projected_aux h (Fintype.card_fin 512) (A := fun bits r (j : Fin n) => (entry bits r j : ℝ)) (MatrixTail.proxy_entry hn) hψ hw eu eψ hu hy hL
/-- A union bound over a finite type. -/
theorem union_le {E : ι → X → Prop} {ε : ℝ} {n : ℕ} (hn : Fintype.card ι ≤ n)
    (h : ∀ i, mean p (fun x => ind (E i x)) ≤ .ofReal ε) : mean p (fun x => ind (∃ i, E i x)) ≤ .ofReal (n * ε) := by
  have := mean_ind_exists_le univ p E
  simp only [mem_univ, true_and] at this
  refine this.trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_)
  rw [nsmul_eq_mul, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, card_univ]
  gcongr
theorem union_le₂ {E : ι → X → Y → Prop} {ε : ℝ} {n : ℕ} (hn : Fintype.card ι ≤ n)
    (h : ∀ i, mean p (fun x => mean q fun y => ind (E i x y)) ≤ .ofReal ε) :
    mean p (fun x => mean q fun y => ind (∃ i, E i x y)) ≤ .ofReal (n * ε) := by
  simpa only [mean_bind, mean_map] using union_le (p := p.bind fun x => q.map (x, ·)) (E := fun i z => E i z.1 z.2) hn
    fun i => by simpa only [mean_bind, mean_map] using h i
theorem add_le_ofReal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ c) : ENNReal.ofReal a + .ofReal b ≤ .ofReal c :=
  (ENNReal.ofReal_add ha hb).ge.trans (ENNReal.ofReal_le_ofReal h)
end Graupel.Keygen.Whole.Rate
