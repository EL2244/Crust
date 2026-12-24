import LowerBounds.Reject.Placed.Statement
import LowerBounds.Reject.Discrete.Witness.Mldsa
/-! # Rime's test is key-free on admitted challenges

The filter bounds the stretch of a challenge by `49 + 1024` in squares, in place of `49²`, which lowers the moments of the
ratio of masses. -/
noncomputable section
namespace LowerBounds.Reject.Placed
open MeasureTheory ProbabilityTheory Real Finset Function Common LowerBounds.Reject.Discrete
open Gauss (seen negacyclic laplace_general seen_smul row_sq error_le)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type}

/-- Rows of squared length `τ` whose products have squares of sum at most `F²` stretch by at most `τ + F` in squares. -/
theorem seen_le (C : Matrix (Fin n) (Fin n) ℝ) {τ F : ℝ} (hF : 0 ≤ F) (h1 : ∀ a, ∑ b, C a b ^ 2 = τ)
    (h2 : ∑ a, ∑ a' ∈ univ.erase a, (∑ b, C a b * C a' b) ^ 2 ≤ F ^ 2) (v : Fin n → ℝ) :
    seen C v ≤ (τ + F) * ∑ a, v a ^ 2 := by
  let g : Fin n × Fin n → ℝ := fun p => if p.2 = p.1 then 0 else ∑ b, C p.1 b * C p.2 b
  have e1 : seen C v = ∑ a, ∑ a', (∑ b, C a b * C a' b) * (v a * v a') := by
    simp only [seen, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun b _ => by ring
  have e2 : ∀ a, ∑ a', (∑ b, C a b * C a' b) * (v a * v a') = τ * v a ^ 2 + ∑ a', g (a, a') * (v a * v a') := fun a => by
    rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase univ (fun a' => g (a, a') * (v a * v a')) (mem_univ a)]
    have : ∑ b, C a b * C a b = τ := by rw [← h1 a]; exact sum_congr rfl fun b _ => by ring
    rw [this]
    simp only [g, if_true, zero_mul, zero_add]
    congr 1
    · ring
    · exact sum_congr rfl fun a' ha => by rw [if_neg (ne_of_mem_erase ha)]
  have e3 : ∑ p, g p ^ 2 ≤ F ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) h2
    rw [← add_sum_erase univ _ (mem_univ a)]
    simp only [g, if_true]
    rw [zero_pow two_ne_zero, zero_add]
    exact sum_congr rfl fun a' ha => by rw [if_neg (ne_of_mem_erase ha)]
  have e4 : ∑ p : Fin n × Fin n, (v p.1 * v p.2) ^ 2 = (∑ a, v a ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq (∑ a, v a ^ 2), sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
  have hv : 0 ≤ ∑ a, v a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  have e5 : ∑ p, g p * (v p.1 * v p.2) ≤ F * ∑ a, v a ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (sum_mul_sq_le_sq_mul_sq univ g fun p => v p.1 * v p.2).trans ?_
    rw [e4, mul_pow]
    exact mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
  rw [Fintype.sum_prod_type] at e5
  rw [e1, sum_congr rfl fun a _ => e2 a, sum_add_distrib, ← mul_sum, add_mul]
  exact add_le_add le_rfl e5

/-- The sign that a shift by `t` places gives at place `a`. -/
def wrap (a t : Fin 256) : ℝ := if a.val + t.val < 256 then 1 else -1

theorem wrap_sq (a t : Fin 256) : wrap a t ^ 2 = 1 := by unfold wrap; split_ifs <;> norm_num

theorem negacyclic_shift (c : Fin 256 → ℤ) (a b t : Fin 256) :
    negacyclic c (a + t) (b + t) = wrap a t * wrap b t * negacyclic c a b := by
  have ha := a.2
  have hb := b.2
  have ht := t.2
  simp only [negacyclic, wrap, add_sub_add_right_eq_sub, Fin.le_def, Fin.val_add]
  split_ifs <;> first | omega | ring

/-- Products of rows depend, up to sign, on the distance of the rows alone. -/
theorem gram_shift (c : Fin 256 → ℤ) (k t : Fin 256) :
    (∑ b, negacyclic c (k + t) b * negacyclic c t b) ^ 2 = (∑ b, negacyclic c k b * negacyclic c 0 b) ^ 2 := by
  rw [← Equiv.sum_comp (Equiv.addRight t) fun b => negacyclic c (k + t) b * negacyclic c t b]
  have e : ∀ b, negacyclic c (k + t) (b + t) * negacyclic c t (b + t) =
      wrap k t * wrap 0 t * (negacyclic c k b * negacyclic c 0 b) := fun b => by
    have h := negacyclic_shift c 0 b t
    rw [zero_add] at h
    rw [negacyclic_shift, h]
    linear_combination (wrap k t * wrap 0 t * negacyclic c k b * negacyclic c 0 b) * wrap_sq b t
  simp only [Equiv.coe_addRight, e, ← mul_sum, mul_pow, wrap_sq, one_mul]

theorem gram_sum (c : Fin 256 → ℤ) : ∑ a, ∑ a' ∈ univ.erase a, (∑ b, negacyclic c a b * negacyclic c a' b) ^ 2 =
    256 * ∑ k ∈ univ.erase 0, (∑ b, negacyclic c k b * negacyclic c 0 b) ^ 2 := by
  have e : ∀ a, ∑ a' ∈ univ.erase a, (∑ b, negacyclic c a b * negacyclic c a' b) ^ 2 =
      ∑ k ∈ univ.erase 0, (∑ b, negacyclic c k b * negacyclic c 0 b) ^ 2 := fun a => by
    refine sum_equiv (Equiv.subLeft a) (fun i => ?_) fun i _ => ?_
    · simp only [mem_erase, mem_univ, and_true, Equiv.subLeft_apply, ne_eq, sub_eq_zero]
      exact not_congr eq_comm
    · rw [Equiv.subLeft_apply, ← gram_shift c (a - i) i, sub_add_cancel]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem mgf_top (C : Matrix (Fin n) (Fin n) ℝ) {top s k : ℝ} (v : ℝ≥0) (ht : 0 < top) (hs : 0 ≤ s)
    (hv : 2 * (s * v) * top < 1) (h1 : ∑ a, ∑ b, C a b ^ 2 ≤ 2 * top * k)
    (h2 : ∀ v : Fin n → ℝ, seen C v ≤ top * ∑ a, v a ^ 2) :
    ∫⁻ z, ENNReal.ofReal (exp (s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v) ≤
      ENNReal.ofReal ((1 - 2 * (s * v) * top) ^ (-k)) := by
  have hg : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp
  have hm : Measurable fun z : Fin n → ℝ => ENNReal.ofReal (exp (s * seen C z)) := by unfold seen; fun_prop
  have hq : √top ^ 2 = top := sq_sqrt ht.le
  have hb : 0 < 1 + 2 * -(s * v) * √top ^ 2 := by rw [hq]; linarith
  obtain ⟨h0, h⟩ := laplace_general C (sqrt_pos.2 ht) hb (by rw [hq]; exact h2)
  rw [hg, ← Measure.pi_map_pi (fun _ => Measurable.aemeasurable (by fun_prop)), lintegral_map hm (by fun_prop)]
  simp_rw [seen_smul, sq_sqrt v.coe_nonneg, ← mul_assoc]
  simp only [neg_mul, neg_neg, hq] at h0 h
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero h0) (ae_of_all _ fun z => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  rw [show 1 + 2 * -(s * v) * top = 1 - 2 * s * v * top by ring]
  refine rpow_le_rpow_of_exponent_ge (by linarith) (sub_le_self _ (by positivity)) (neg_le_neg ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem ratio_moment_top {M : Model T R n D} (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D) (h : M.PiecesOk)
    (hρ : M.LightTails ρ) {top k : ℝ} (ht : 0 < top) (h1 : ∑ a, ∑ b, (M.chal d a b : ℝ) ^ 2 ≤ 2 * top * k)
    (h2 : ∀ v : Fin n → ℝ, seen (fun a b => (M.chal d a b : ℝ)) v ≤ top * ∑ a, v a ^ 2) (s : ℕ)
    (hs : ∀ r, (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top < 1) :
    ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤
      .ofReal (∏ r, (1 - (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top) ^ (-k)) := by
  have hm : ∀ u : Vec R n, Measurable fun g =>
      ENNReal.ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * u i)) := fun u => by
    unfold Gauss.Model.coef; fun_prop
  rw [Model.stateDist, lintegral_prod _ (measurable_of_countable _).aemeasurable]
  refine (lintegral_mono (Model.moment_inner ρ j d h s)).trans ?_
  refine (lintegral_lintegral_swap (μ := M.keyDist j) (ν := (M.same ρ).pieceDist j)
    (f := fun (u : Vec R n) g => ENNReal.ofReal (exp (∑ i, √((s : ℝ) ^ 2 + s) * (M.same ρ).coef j d g i * u i)))
    (measurable_from_prod_countable_right hm).aemeasurable).trans_le ?_
  have hf : ∀ r, Measurable fun y : Fin n → ℝ =>
      ENNReal.ofReal (exp ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * seen ((M.same ρ).chal d) y)) := fun r => by
    unfold seen; fun_prop
  have hc' := Measure.infinitePi_map_curry (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 ((M.same ρ).pieceVar j r))
  simp only [Measure.infinitePi_eq_pi] at hc'
  have := Gauss.lintegral_pi_prod (fun r : Fin R => Measure.pi fun _ : Fin n => gaussianReal 0 ((M.same ρ).pieceVar j r)) hf
  rw [← hc', lintegral_map_equiv] at this
  refine (lintegral_mono (Model.moment_key ρ j d hρ s)).trans (this.trans_le ?_)
  rw [ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (sub_pos.2 (hs r)).le _]
  refine prod_le_prod' fun r _ => ?_
  have e : 2 * ((s ^ 2 + s) / 2 * (M.same ρ).factor j r * (M.same ρ).pieceVar j r) * top =
      (s ^ 2 + s) * (ρ j r ^ 2 / M.piece j r ^ 2) * top := by
    have := Model.piece_ne j h r
    rw [Gauss.Model.factor, Model.same_var ρ j h]; simp only [Model.same]; field_simp
  rw [← e]
  exact mgf_top ((M.same ρ).chal d) _ ht (mul_nonneg (by positivity) ((M.same ρ).factor_nonneg j r)) (e ▸ hs r) h1 h2

theorem rpow_le_eighth {x y X : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hX : 0 ≤ X) (h : 1 ≤ y ^ 47 * X ^ 8) :
    x ^ (-(47 / 8 : ℝ)) ≤ X := by
  refine (rpow_le_rpow_of_nonpos hy hxy (by norm_num)).trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) hX (n := 8) (by norm_num), ← rpow_natCast, ← rpow_mul hy.le,
    show -(47 / 8 : ℝ) * (8 : ℕ) = -((47 : ℕ) : ℝ) by norm_num, rpow_neg hy.le, rpow_natCast,
    inv_le_iff_one_le_mul₀' (by positivity)]
  exact h

theorem inClass {V m N v₁ v₂ : ℝ} {keys : Fin 11 → PMF ℤ} (hl : ∀ r, Light (keys r) (if r.val < 5 then v₁ else v₂))
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hV : 9 ≤ V) (hT : 0 < T) (hm : 0 < m) (s : ℕ) (hs : 0 < s) {y₁ y₂ X₁ X₂ : ℝ}
    (h₁ : 0 < y₁) (h₂ : 0 < y₂) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (a₁ : y₁ ≤ 1 - (s ^ 2 + s) * (v₁ / (32 * V)) * 1073)
    (a₂ : y₂ ≤ 1 - (s ^ 2 + s) * (v₂ / V) * 1073) (b₁ : 1 ≤ y₁ ^ 47 * X₁ ^ 8) (b₂ : 1 ≤ y₂ ^ 47 * X₂ ^ 8)
    (he : (1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6) / (2.7182818283 * s) ^ 2 ≤
      1 / 2 ^ 64 * (1 / m - (1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6)))
    (h0 : 0 ≤ 1 / m - (1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6))
    (hp : 1 / N ≤ (1 / m - (1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6)) ^ T) : InClass T V keys m N := by
  intro D M hrow hfil htest
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hV0 : 0 < V := by linarith
  have hsq : ∀ j r, M.piece j r ^ 2 = if r.val < 5 then 32 * V else V := fun j r => by
    rw [htest.1 j]; beta_reduce; split_ifs <;> exact sq_sqrt (by positivity)
  have hP : M.PiecesOk := by
    refine ⟨fun r => ?_, fun j r => ?_, fun r => ?_⟩
    · rw [hrow.1]; beta_reduce; split_ifs <;> positivity
    · rw [htest.1 j]; beta_reduce; split_ifs <;> exact le_sqrt_of_sq_le (by linarith)
    · simp only [hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrow.1]; beta_reduce
      split_ifs <;> rw [sq_sqrt (by positivity)] <;> exact le_of_eq (mul_comm _ _)
  have hq : ∀ r : Fin 11, √(if r.val < 5 then v₁ else v₂) ^ 2 = if r.val < 5 then v₁ else v₂ := fun r =>
    sq_sqrt (by split_ifs; exacts [hv₁, hv₂])
  have hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤
      ENNReal.ofReal (X₁ ^ 5 * X₂ ^ 6) := fun j d => by
    obtain ⟨c, hc, e⟩ := hrow.2.2 d
    have hr : ∀ a, ∑ b, (M.chal d a b : ℝ) ^ 2 = 49 := fun a => by simp only [e]; exact row_sq hc a
    have hy0 : ∀ r : Fin 11, 0 < if r.val < 5 then y₁ else y₂ := fun r => by split_ifs; exacts [h₁, h₂]
    have hy : ∀ r : Fin 11, (if r.val < 5 then y₁ else y₂) ≤
        1 - (s ^ 2 + s) * (√(if r.val < 5 then v₁ else v₂) ^ 2 / M.piece j r ^ 2) * 1073 := fun r => by
      rw [hsq, hq]; split_ifs; exacts [a₁, a₂]
    refine (ratio_moment_top (fun _ r => √(if r.val < 5 then v₁ else v₂)) j d hP (fun j r t => ?_) (top := 1073) (k := 47 / 8)
      (by norm_num)
      (by simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num) (fun v => ?_) s
      fun r => by linarith [hy r, hy0 r]).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [hrow.2.1 j, hq]; exact hl r t
    · have hf : ∑ k ∈ univ.erase 0, (∑ b, (M.chal d k b : ℝ) * M.chal d 0 b) ^ 2 ≤ 2 * 2048 := by exact_mod_cast hfil d
      have := seen_le (fun a b => (M.chal d a b : ℝ)) (τ := 49) (F := 1024) (by norm_num) hr (by
        simp only [e] at hf ⊢
        rw [gram_sum]; linarith) v
      rwa [show (49 : ℝ) + 1024 = 1073 by norm_num] at this
    refine (prod_le_prod₀ (g := fun r => if r.val < 5 then X₁ else X₂)
      (fun r _ => rpow_nonneg ((hy0 r).le.trans (hy r)) _) fun r _ => rpow_le_eighth (hy0 r) (hy r) ?_ ?_).trans ?_
    · split_ifs; exacts [hX₁, hX₂]
    · split_ifs; exacts [b₁, b₂]
    · rw [prod_ite, prod_const, prod_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
        show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]
  obtain ⟨t1, t2, t3⟩ := Model.localCut (M := M) hP (g := 1 / m) (by positivity) hs (by norm_num) (by positivity)
    htest.2 hμ (error_le hs (by positivity) he)
  exact ⟨t1, hP, t2, (ENNReal.ofReal_le_ofReal hp).trans ((ENNReal.ofReal_pow h0 T).trans_le t3)⟩

theorem light_stock' (r : Fin 11) : Light (stock r) (if r.val < 5 then 20 / 3 else 20 / 3) := by
  rw [ite_self]; exact light_stock

theorem light_gaussian {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂) (r : Fin 11) :
    Light (gaussian v₁ v₂ r) (if r.val < 5 then v₁ else v₂) := by
  unfold gaussian
  split_ifs
  · simpa [sq_sqrt h₁.le] using light_gauss (sqrt_pos.2 h₁).ne'
  · simpa [sq_sqrt h₂.le] using light_gauss (sqrt_pos.2 h₂).ne'

theorem testInClass_holds : TestInClass := by
  refine ⟨⟨inClass light_stock' ?_ ?_ ?_ ?_ ?_ 117 ?_ (y₁ := 0.9861) (y₂ := 0.5567) (X₁ := 1.0858) (X₂ := 31.23)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass light_stock' ?_ ?_ ?_ ?_ ?_ 100 ?_ (y₁ := 0.9859) (y₂ := 0.5518) (X₁ := 1.0871) (X₂ := 32.9)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass light_stock' ?_ ?_ ?_ ?_ ?_ 82 ?_ (y₁ := 0.9858) (y₂ := 0.5458) (X₁ := 1.0877) (X₂ := 35.08)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass light_stock' ?_ ?_ ?_ ?_ ?_ 73 ?_ (y₁ := 0.9854) (y₂ := 0.5333) (X₁ := 1.0903) (X₂ := 40.2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ ?_ 152 ?_ (y₁ := 0.7128) (y₂ := 0.6413) (X₁ := 7.31) (X₂ := 13.6)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ ?_ 124 ?_ (y₁ := 0.713) (y₂ := 0.627) (X₁ := 7.297) (X₂ := 15.53)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num

end LowerBounds.Reject.Placed
