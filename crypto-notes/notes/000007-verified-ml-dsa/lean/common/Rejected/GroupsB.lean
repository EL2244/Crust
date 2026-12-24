import Rejected.Groups
open Finset Real
namespace Rejected
noncomputable section
open Classical
attribute [local irreducible] q suppIn

open Norm Polynomial in
/-- sepNorm with the Euclidean norm. -/
theorem sepNormE (e : ℕ) (he : e ≤ 8) (X : ℕ) (U : ℕ → ℤ) (Z : Finset ℕ) (hZ : Z ⊆ range (2 ^ e))
    (hU : ∀ s ∈ Z, ∑ t ∈ range (2 ^ e), (U t : Zq) * ((zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1)) ^ t = 0)
    (hB : ∑ t ∈ range (2 ^ e), U t ^ 2 ≤ X) (h : X ^ 2 ^ e < q ^ (2 * Z.card)) :
    ∀ t < 2 ^ e, U t = 0 := by
  have hX : ∀ t < 2 ^ e, |U t| ≤ X := fun t ht => by
    have h1 : U t ^ 2 ≤ X :=
      le_trans (single_le_sum (f := fun t => U t ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 ht)) hB
    have h2 : |U t| ≤ U t ^ 2 := by
      rw [← sq_abs]
      rcases (abs_nonneg (U t)).eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith
    exact h2.trans h1
  rcases Nat.eq_zero_or_pos X with rfl | hX0
  · intro t ht; have := abs_le.1 (hX t ht); omega
  obtain ⟨N, hN⟩ := univ_norm e (pol (2 ^ e) U)
  obtain ⟨x, h1, hx⟩ := exists_root e
  have h2 : N ^ 2 ≤ ((X ^ 2 ^ e : ℕ) : ℤ) := by
    have hXR : (0 : ℝ) < X := by exact_mod_cast hX0
    have h2 := amgm' (2 ^ e) (Nat.two_pow_pos e)
      (fun s => ‖∑ t ∈ range (2 ^ e), (U t : ℂ) * (x ^ (2 * s + 1)) ^ t‖ ^ 2) (fun _ => sq_nonneg _)
      (X : ℝ) hXR (by
        rw [parseval e U x h1 hx, Nat.cast_pow, Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast hB)
    simp only [← aeval_pol] at h2
    rw [prod_pow, ← norm_prod, hN ℂ x hx, Complex.norm_intCast, sq_abs] at h2
    exact_mod_cast h2
  have h3 := pow_dvd_pow_of_dvd (q_dvd e he U Z hZ hU N hN) 2
  have h4 : N ^ 2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h3
    rw [abs_of_nonneg (sq_nonneg N), ← pow_mul, mul_comm]
    exact lt_of_le_of_lt h2 (by exact_mod_cast h)
  have h5 := hN ℂ x hx
  rw [pow_eq_zero_iff two_ne_zero |>.1 h4, Int.cast_zero, prod_eq_zero_iff] at h5
  obtain ⟨s, _, hs⟩ := h5
  refine indep e (x ^ (2 * s + 1)) ?_ X U hX hs
  rw [← pow_mul, mul_comm, pow_mul, hx, pow_succ, pow_mul]; simp

/-- m coefficients whose squares sum to more than X have weight at most ω. -/
def GB (a : ℝ) (m X : ℕ) (ω : ℝ) : Prop :=
  ∀ x : ℕ → Zq, (X : ℤ) < ∑ t ∈ range m, (x t).valMinAbs ^ 2 → ∏ t ∈ range m, w a (x t) ≤ ω

namespace Groups

theorem sepCE (e : ℕ) (he : e ≤ 8) (T : Finset (Fin 256)) (R : Finset Zq) (hR : ∀ s ∈ T, cls e s ∈ R)
    (r : ℕ) (hr : R.card ≤ r) (d : Poly) (j X : ℕ) (U : ℕ → ℤ)
    (hU : ∀ t < 2 ^ e, (U t : Zq) = ∑ s ∈ T, d s * root s ^ (j + 2 ^ (8 - e) * t))
    (hB : ∑ t ∈ range (2 ^ e), U t ^ 2 ≤ X) (h : X ^ 2 ^ e < q ^ (2 * (2 ^ e - r))) :
    ∀ t < 2 ^ e, U t = 0 := by
  let y : ℕ → Zq := fun s => (zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1)
  let p : ℕ → Prop := fun s => ∀ x ∈ R, x * y s ≠ 1
  have hc : ((range (2 ^ e)).filter fun s => ¬ p s).card ≤ R.card := by
    apply card_le_card_of_injOn (fun s => (y s)⁻¹)
    · intro s hs
      have h1 := (mem_filter.1 (mem_coe.1 hs)).2
      have h2 : ∃ x ∈ R, x * y s = 1 := by
        by_contra hn
        exact h1 fun x hx hxy => hn ⟨x, hx, hxy⟩
      obtain ⟨x, hx, hxy⟩ := h2
      have : (y s)⁻¹ = x := (eq_inv_of_mul_eq_one_left hxy).symm
      show (y s)⁻¹ ∈ (R : Set Zq)
      rw [this]; exact mem_coe.2 hx
    · intro s hs t ht hst
      exact node_inj he (mem_range.1 (mem_filter.1 (mem_coe.1 hs)).1) (mem_range.1 (mem_filter.1 (mem_coe.1 ht)).1)
        (inv_injective hst)
  have hsum := card_filter_add_card_filter_not (s := range (2 ^ e)) p
  rw [card_range] at hsum
  have hq : 0 < q := by rw [q_val]; omega
  refine sepNormE e he X U ((range (2 ^ e)).filter p) (filter_subset _ _) ?_ hB
    (lt_of_lt_of_le h (Nat.pow_le_pow_right hq (by omega)))
  intro s' hs'
  have hp : p s' := (mem_filter.1 hs').2
  have h1 : ∑ t ∈ range (2 ^ e), (U t : Zq) * y s' ^ t
      = ∑ t ∈ range (2 ^ e), ∑ s ∈ T, d s * root s ^ j * (cls e s * y s') ^ t := by
    refine sum_congr rfl fun t ht => ?_
    rw [hU t (mem_range.1 ht), sum_mul]
    refine sum_congr rfl fun s _ => ?_
    unfold cls
    rw [pow_add, pow_mul, mul_pow, mul_assoc, mul_assoc, mul_assoc]
  show ∑ t ∈ range (2 ^ e), (U t : Zq) * y s' ^ t = 0
  rw [h1, sum_comm]
  refine sum_eq_zero fun s hs => ?_
  rw [← mul_sum]
  have h2 := mul_geom_sum (cls e s * y s') (2 ^ e)
  have h3 : (cls e s * y s') ^ 2 ^ e = 1 := by
    rw [mul_pow, cls_pow he, node_pow he, neg_mul_neg, one_mul]
  rw [h3, sub_self] at h2
  rcases mul_eq_zero.1 h2 with h4 | h4
  · exact absurd (sub_eq_zero.1 h4) (hp _ (hR s hs))
  · rw [h4, mul_zero]

theorem prod_groupsE (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (g m c : ℕ) (ω : ℝ)
    (h : ∀ o, ∃ i < c, ∏ t ∈ range m, f (o + i + g * t) ≤ ω) : ∏ i ∈ range (m * g), f i ≤ ω ^ (g / c) := by
  rw [Window.prod_blocks f g m, prod_comm]
  have F0 : ∀ j, 0 ≤ ∏ t ∈ range m, f (t * g + j) := fun j => prod_nonneg fun t _ => h0 _
  have F1 : ∀ j, ∏ t ∈ range m, f (t * g + j) ≤ 1 := fun j => prod_le_one₀ (fun t _ => h0 _) fun t _ => h1 _
  refine le_trans (Window.prod_le_blocks (fun j => ∏ t ∈ range m, f (t * g + j)) F0 F1 c (g / c) g
    (Nat.div_mul_le_self g c)) ?_
  refine le_trans (prod_le_prod₀ (g := fun _ => ω) (fun b _ => prod_nonneg fun s _ => F0 _) fun b _ => ?_) ?_
  · obtain ⟨i, hi, hf⟩ := h (b * c)
    refine le_trans (prod_le_factor (range c) (fun s => ∏ t ∈ range m, f (t * g + (b * c + s)))
      (fun s => F0 _) (fun s => F1 _) (mem_range.2 hi)) ?_
    refine le_trans (le_of_eq (prod_congr rfl fun t _ => ?_)) hf
    rw [show t * g + (b * c + i) = b * c + i + g * t by rw [Nat.mul_comm t g]; omega]
  · rw [prod_const, card_range]

theorem pointwiseE {a : ℝ} (ha : 0 < a) (e : ℕ) (he : e ≤ 8) (T : Finset (Fin 256)) (d : Poly) (hd : d ∈ suppIn T)
    (s0 : Fin 256) (hs0 : s0 ∈ T) (hd0 : d s0 ≠ 0) (c r X : ℕ) (ω : ℝ)
    (hc : (T.filter fun s => cls e s = cls e s0).card ≤ c) (hr : (T.image (cls e)).card ≤ r)
    (h : X ^ 2 ^ e < q ^ (2 * (2 ^ e - r))) (hω : GB a (2 ^ e) X ω) :
    ∏ i : Fin 256, w a (synth d i) ≤ ω ^ (2 ^ (8 - e) / c) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => w a (synth d i)) 256]
  have h256 : range 256 = range (2 ^ e * 2 ^ (8 - e)) := by rw [Nat.mul_comm, gm he]
  rw [h256]
  apply prod_groupsE (fun i => w a (synth d i)) (fun i => w_nonneg ha _) (fun i => w_le_one a _)
  intro o
  by_contra hn
  have hsmall : ∀ i < c, ∑ t ∈ range (2 ^ e), (synth d (o + i + 2 ^ (8 - e) * t)).valMinAbs ^ 2 ≤ X := by
    intro i hi
    by_contra hlt
    exact hn ⟨i, hi, hω (fun t => synth d (o + i + 2 ^ (8 - e) * t)) (not_le.1 hlt)⟩
  have hz : ∀ i < c, ∑ s ∈ T.filter (fun s => cls e s = cls e s0), d s * root s ^ (o + i) = 0 := by
    intro i hi
    apply class_zero T d hd (o + i) _ _ (mem_image_of_mem _ hs0)
    apply stride_zero he
    intro t ht
    apply (ZMod.valMinAbs_eq_zero _).1
    exact sepCE e he T (T.image (cls e)) (fun s hs => mem_image_of_mem _ hs) r hr d (o + i) X
      (fun t => (synth d (o + i + 2 ^ (8 - e) * t)).valMinAbs)
      (fun t _ => by rw [ZMod.coe_valMinAbs, Window.synth_eq T d hd]) (hsmall i hi) h t ht
  have hv := vandermonde (T.filter fun s => cls e s = cls e s0) root (fun s => d s * root s ^ o)
    (fun s _ t _ hst => root_injective hst) (fun t ht => by
      rw [← hz t (lt_of_lt_of_le ht hc)]
      exact sum_congr rfl fun s _ => by rw [pow_add, mul_assoc]) s0 (mem_filter.2 ⟨hs0, rfl⟩)
  rcases mul_eq_zero.1 hv with h1 | h1
  · exact hd0 h1
  · exact pow_ne_zero _ (root_ne_zero s0) h1

theorem one_add_sum_le (ξ : ℕ → ℝ) (h : ∀ t, 1 ≤ ξ t) (m : ℕ) :
    1 + ∑ t ∈ range m, (ξ t - 1) ≤ ∏ t ∈ range m, ξ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 : 0 ≤ ∑ t ∈ range m, (ξ t - 1) := sum_nonneg fun t _ => sub_nonneg.2 (h t)
    have h2 := sub_nonneg.2 (h m)
    have h3 := mul_le_mul_of_nonneg_right ih (le_trans zero_le_one (h m))
    nlinarith [mul_nonneg h1 h2]

end Groups
open Groups

theorem gb_one {a : ℝ} (ha : 0 < a) (m X : ℕ) : GB a m X 1 :=
  fun x _ => prod_le_one₀ (fun t _ => w_nonneg ha _) fun t _ => w_le_one a _

/-- Either one coefficient exceeds Y, or w ≤ c / |x| on all of them. -/
theorem gb {a : ℝ} (ha : 0 < a) (m X Y : ℕ) (c ω : ℝ) (hc : 0 < c) (hω0 : 0 ≤ ω)
    (hlin : ∀ x : Zq, 1 ≤ size x → size x ≤ Y → w a x * size x ≤ c)
    (hbig : ∀ x : Zq, (Y : ℤ) + 1 ≤ size x → w a x ≤ ω) (hω : c ^ 2 ≤ ω ^ 2 * (X - (m - 1) * c ^ 2)) :
    GB a m X ω := by
  intro x hx
  by_cases hb : ∃ t < m, (Y : ℤ) + 1 ≤ size (x t)
  · obtain ⟨t, ht, h⟩ := hb
    exact le_trans (prod_le_factor (range m) (fun t => w a (x t)) (fun _ => w_nonneg ha _) (fun _ => w_le_one a _)
      (mem_range.2 ht)) (hbig _ h)
  have hc2 : 0 < c ^ 2 := by positivity
  let ξ : ℕ → ℝ := fun t => max 1 (((x t).valMinAbs : ℝ) ^ 2 / c ^ 2)
  have h1 := one_add_sum_le ξ (fun t => le_max_left _ _) m
  have h2 : (X : ℝ) / c ^ 2 - m ≤ ∑ t ∈ range m, (ξ t - 1) := by
    have hX : (X : ℝ) ≤ ∑ t ∈ range m, ((x t).valMinAbs : ℝ) ^ 2 := by exact_mod_cast hx.le
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    refine sub_le_sub_right (le_trans (div_le_div_of_nonneg_right hX hc2.le) ?_) _
    rw [sum_div]
    exact sum_le_sum fun t _ => le_max_right _ _
  have h3 : ∏ t ∈ range m, (w a (x t) ^ 2 * ξ t) ≤ 1 := by
    refine prod_le_one₀ (fun t _ => mul_nonneg (sq_nonneg _) (le_trans zero_le_one (le_max_left _ _))) fun t ht => ?_
    have w0 := w_nonneg ha (x t)
    have w1 := w_le_one a (x t)
    rcases le_total (((x t).valMinAbs : ℝ) ^ 2 / c ^ 2) 1 with h | h
    · simp only [ξ, max_eq_left h]; nlinarith
    · simp only [ξ, max_eq_right h]
      have hs : 1 ≤ size (x t) := by
        by_contra hn
        have h0 : (x t).valMinAbs = 0 := by
          have := abs_nonneg (x t).valMinAbs
          unfold size at hn
          exact abs_eq_zero.1 (by omega)
        rw [h0] at h; norm_num at h
      have hY : size (x t) ≤ Y := by
        by_contra hn
        exact hb ⟨t, mem_range.1 ht, by omega⟩
      have h4 := hlin _ hs hY
      have h5 : (0 : ℝ) ≤ (size (x t) : ℤ) := by exact_mod_cast le_trans zero_le_one hs
      have h6 : ((x t).valMinAbs : ℝ) ^ 2 = ((size (x t) : ℤ) : ℝ) ^ 2 := by
        unfold size; rw [Int.cast_abs, sq_abs]
      rw [h6, ← mul_div_assoc, div_le_one hc2, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg w0 h5) h4 2
  rw [prod_mul_distrib, prod_pow] at h3
  have h4 : 1 ≤ ω ^ 2 * (1 + ((X : ℝ) / c ^ 2 - m)) := by
    have e : 1 + ((X : ℝ) / c ^ 2 - m) = (X - (m - 1) * c ^ 2) / c ^ 2 := by field_simp; ring
    rw [e, ← mul_div_assoc, le_div_iff₀ hc2, one_mul]; exact hω
  have h5 : 1 ≤ ∏ t ∈ range m, ξ t :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun t _ => sub_nonneg.2 (le_max_left _ _))) h1
  have h6 : 1 ≤ ω ^ 2 * ∏ t ∈ range m, ξ t :=
    le_trans h4 (mul_le_mul_of_nonneg_left (le_trans (by linarith) h1) (sq_nonneg _))
  have h7 : (∏ t ∈ range m, w a (x t)) ^ 2 ≤ ω ^ 2 := le_of_mul_le_mul_right (le_trans h3 h6) (by linarith)
  exact (pow_le_pow_iff_left₀ (prod_nonneg fun t _ => w_nonneg ha _) hω0 two_ne_zero).1 h7

/-- A bound on Ssum from the Euclidean norm of each group of coefficients. -/
theorem groups3 {a : ℝ} (ha : 0 < a) (e1 e : ℕ) (he1 : e1 ≤ e) (he : e ≤ 8) (T : Finset (Fin 256)) (hT : T.Nonempty)
    (X1 : ℕ) (ω1 : ℝ) (X : ℕ → ℕ) (ω : ℕ → ℝ) (Ω : ℝ)
    (h1 : X1 ^ 2 ^ e1 < q ^ (2 * (2 ^ e1 - 1))) (h10 : 0 ≤ ω1)
    (hω1 : GB a (2 ^ e1) X1 ω1) (hΩ1 : ω1 ^ (2 ^ (8 - e1) / T.card) ≤ Ω)
    (h : ∀ r', 2 ≤ r' → r' ≤ T.card → X r' ^ 2 ^ e < q ^ (2 * (2 ^ e - r')) ∧ 0 ≤ ω r' ∧
      GB a (2 ^ e) (X r') (ω r') ∧ ω r' ^ (2 ^ (8 - e) / (T.card / r')) ≤ Ω) :
    Ssum a T ≤ 1 + (q : ℝ) ^ T.card * Ω := by
  refine sum_le_of_pointwise ha T _ (le_trans (pow_nonneg h10 _) hΩ1) fun d hd hd0 => ?_
  obtain ⟨s0, hs0⟩ := exists_ne hd0
  have hs0T : s0 ∈ T := by_contra fun hn => hs0 (Window.mem_suppIn.1 hd s0 hn)
  let T' := T.filter fun s => d s ≠ 0
  have hsub : T'.card ≤ T.card := card_filter_le _ _
  have hd' : d ∈ suppIn T' := Window.mem_suppIn.2 fun s hs => by
    by_contra hne
    have hsT : s ∈ T := by_contra fun hn => hne (Window.mem_suppIn.1 hd s hn)
    exact hs (mem_filter.2 ⟨hsT, hne⟩)
  have hs0' : s0 ∈ T' := mem_filter.2 ⟨hs0T, hs0⟩
  by_cases hr : 2 ≤ (T'.image (cls e)).card
  · obtain ⟨s, hs, hcs⟩ := small_class T' (cls e) ⟨s0, hs0'⟩ T.card hsub
    obtain ⟨g1, _, g4, g5⟩ := h _ hr (le_trans card_image_le hsub)
    exact le_trans (pointwiseE ha e he T' d hd' s hs (mem_filter.1 hs).2 _ _ _ _ hcs le_rfl g1 g4) g5
  · have h1c : (T'.image (cls e1)).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
      have hst : cls e s = cls e t :=
        card_le_one.1 (by omega) _ (mem_image_of_mem _ hs) _ (mem_image_of_mem _ ht)
      have hp : ∀ u, cls e1 u = cls e u ^ 2 ^ (e - e1) := fun u => by
        unfold cls; rw [← pow_mul, ← pow_add]; congr 2; omega
      rw [hp, hp, hst]
    exact le_trans (pointwiseE ha e1 (le_trans he1 he) T' d hd' s0 hs0' hs0 T.card 1 X1 ω1
      (le_trans (card_filter_le _ _) hsub) h1c h1 hω1) hΩ1

end
end Rejected
