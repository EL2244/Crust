import Ml87.Glaze.Common.Tools.EntropyClash
import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Common.Tools.GaussMass
/-! # Under a uniform matrix, the high bits of the images of two draws seldom agree -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Clash
open Classical Function Common Common.Entropy Common.Slots Common.Gauss
open Finset hiding image
open Negacyclic (modNat_pair pair_div_mod)
open scoped ENNReal
variable {α : Type}

theorem zero_of_roots (J : Finset (Fin 256)) (f : Fin 256 → Fq) (h : ∀ i ∈ J, ev (rt i) f = 0) (h0 : ∀ k : Fin 256, #J ≤ k.val → f k = 0) : f = 0 := by
  set p : Polynomial Fq := ∑ k : Fin 256, Polynomial.monomial k.val (f k) with hp
  have hc (k : Fin 256) : p.coeff k = f k := by
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, if_true]
  have hd : p.degree < #(J.image rt) := by
    rw [card_image_of_injective _ rt_injective, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with e
    exacts [h0 k (by omega), rfl]
  have hz : p = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hd fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    simpa only [hp, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ev] using h i hi
  funext k
  rw [← hc, hz]; rfl
theorem le_of_sq {x K e : ℝ≥0∞} (h : x * x ≤ K) (h0 : e ≠ 0) (h1 : e ≠ ⊤) : x ≤ e + e⁻¹ * K := by
  rcases le_total x e with hx | hx
  · exact hx.trans le_self_add
  · refine le_trans ?_ le_add_self
    calc x = e⁻¹ * (e * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]
      _ ≤ e⁻¹ * K := by gcongr; exact (mul_le_mul_left hx x).trans h
theorem sq_le_pair (l : PMF α) (E : α → Prop) (T : α → α → Prop) (h : ∀ a b, E a → E b → T a b) :
    mean l (fun a => ind (E a)) * mean l (fun a => ind (E a)) ≤ mean l fun b => mean l fun a => ind (T a b) := by
  rw [← mean_mul]
  refine mean_mono _ fun b _ => ?_
  rw [mul_comm, ← mean_mul]
  exact mean_mono _ fun a _ => by rw [← ind_and]; exact ind_mono fun hh => h _ _ hh.2 hh.1
theorem card_places (n : ℕ) (p : Fin 256 → Prop) [DecidablePred p] : #{k : Fin (n * 256) | p k.modNat} = n * #{k : Fin 256 | p k} := by
  have : ({k : Fin (n * 256) | p k.modNat} : Finset _) =
      ((univ : Finset (Fin n)) ×ˢ ({k : Fin 256 | p k} : Finset _)).map finProdFinEquiv.toEmbedding := by
    ext k; rw [mem_map_equiv]; simp [finProdFinEquiv]
  rw [this, card_map, card_product, card_univ, Fintype.card_fin]
theorem card_low {j : ℕ} (hj : j ≤ 256) : #{k : Fin 256 | k.val < j} = j := by rw [Fin.card_filter_val_lt]; omega
theorem card_high {j : ℕ} (hj : j ≤ 256) : #{k : Fin 256 | j ≤ k.val} = 256 - j := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 256))) fun k => k.val < j
  simp only [not_lt, card_low hj, card_univ, Fintype.card_fin] at h
  omega

/-- Each value is the residue of a small integer. -/
def Small (u : Vec 8 Fq) : Prop := ∀ k, ∃ z : ℤ, |z| ≤ 600000 ∧ u k = z
theorem small_of_high {t t' : Vec 8 Fq} (h : high t = high t') : Small (t - t') := fun k => by
  have a := size_le_iff.1 (size_low_le t) k; have b := size_le_iff.1 (size_low_le t') k
  refine ⟨low t k - low t' k, abs_le.2 (by omega), ?_⟩
  have e := congrFun (sub_scaleUp_high t) k; have e' := congrFun (sub_scaleUp_high t') k
  rw [h] at e
  simp only [Pi.sub_apply, modq] at e e' ⊢
  push_cast; linear_combination e - e'
theorem small_image (v : Vec 7 Fq) (u : Vec 8 Fq) : mean (unif Mat) (fun A => ind (Small (A.app v + u))) ≤ ((1 / 4) ^ 8) ^ (256 - #(zeros v)) := by
  choose B hB using reach v
  have hJ : #(zeros v) ≤ 256 := by simpa using card_le_univ (zeros v)
  calc _ = mean (unif (Vec 8 Fq)) fun x => mean (unif Mat) fun A => ind (Small (Mat.app (A + B x) v + u)) := by
        rw [← mean_const (unif (Vec 8 Fq)) (mean (unif Mat) _)]
        exact mean_congr _ fun x _ => (mean_unif_equiv (Equiv.addRight (B x)) fun A : Mat => ind (Small (A.app v + u))).symm
    _ ≤ _ := by
      rw [mean_comm]
      refine mean_le _ fun A _ => ?_
      have h := each_events (fun _ : Fin (8 * 256) => unif Fq) {k | #(zeros v) ≤ k.modNat.val}
        (fun _ k x => ∃ z : ℤ, |z| ≤ 600000 ∧ A.app v k + u k + x = z) (1 / 4) (fun _ _ _ => rfl) fun _ k => window _
      rw [card_places 8 fun k => #(zeros v) ≤ k.val, card_high hJ, pow_mul, ← unif_pi] at h
      refine le_trans (mean_mono _ fun x _ => ind_mono fun hs k hk => ?_) h
      obtain ⟨z, hz, e⟩ := hs k
      exact ⟨z, hz, by rw [← e, add_app, Pi.add_apply, Pi.add_apply, hB x k (mem_filter.1 hk).2, add_right_comm]⟩
variable (p : Fin (7 * 256) → PMF ℤ) {δ : ℝ≥0∞} (hp : ∀ k c, mean (p k) (fun a => ind ((a : Fq) = c)) ≤ δ)
include hp
theorem vanish (y : Vec 7 Fq) (J : Finset (Fin 256)) : mean (each _ p) (fun v => ind (J ⊆ zeros (modq v - y))) ≤ (δ ^ 7) ^ #J := by
  have hJ : #J ≤ 256 := by simpa using card_le_univ J
  let Q : Finset (Fin (7 * 256)) := {k | k.modNat.val < #J}
  let W (v : Vec 7 ℤ) (w : Vec 7 Fq) : Prop := J ⊆ zeros (w - y) ∧ ∀ k ∉ Q, w k = v k
  have h := each_events p Q (fun v k a => (a : Fq) = epsilon (W v) k) δ (fun v v' hv => by
      have : W v = W v' := funext fun w => propext (and_congr_right fun _ => forall₂_congr fun k hk => by rw [hv k hk])
      rw [this]) fun _ _ => hp _ _
  rw [card_places 7 fun k => k.val < #J, card_low hJ, pow_mul] at h
  refine le_trans (mean_mono _ fun v _ => ind_mono fun hv k _ => ?_) h
  have hw : W v (epsilon (W v)) := epsilon_spec ⟨modq v, hv, fun _ _ => rfl⟩
  have hz := zero_of_roots J (elt (modq v) k.divNat - elt (epsilon (W v)) k.divNat) (fun i hi => by
      have h1 := (mem_filter.1 (hv hi)).2 k.divNat
      have h2 := (mem_filter.1 (hw.1 hi)).2 k.divNat
      have e : ∀ w : Vec 7 Fq, elt (w - y) k.divNat = elt w k.divNat - elt y k.divNat := fun _ => rfl
      rw [e, ev_sub] at h1 h2
      rw [ev_sub]; linear_combination h1 - h2)
    fun e he => by
      simp only [Pi.sub_apply, elt]
      rw [hw.2 _ (by simp only [Q, mem_filter, mem_univ, true_and, modNat_pair]; omega)]; exact sub_self _
  have := congrFun hz k.modNat
  simp only [Pi.sub_apply, elt, pair_div_mod, Pi.zero_apply, sub_eq_zero] at this
  exact this
theorem clash (y : Vec 7 Fq) (u : Vec 8 Fq) :
    mean (each _ p) (fun v => mean (unif Mat) fun A => ind (Small (A.app (modq v - y) + u))) ≤ (δ ^ 7 + (1 / 4) ^ 8) ^ 256 :=
  calc _ ≤ mean (each _ p) fun v => ∑ J : Finset (Fin 256), ((1 / 4 : ℝ≥0∞) ^ 8) ^ (256 - #J) * ind (J ⊆ zeros (modq v - y)) :=
        mean_mono _ fun v _ => (small_image ..).trans (le_trans (by simp [ind]) (single_le_sum (fun _ _ => zero_le) (mem_univ (zeros (modq v - y)))))
    _ ≤ ∑ J : Finset (Fin 256), (δ ^ 7) ^ #J * ((1 / 4) ^ 8) ^ (256 - #J) := by
        rw [mean_sum]
        exact sum_le_sum fun J _ => by rw [mean_mul, mul_comm]; exact mul_le_mul_left (vanish p hp y J) _
    _ = _ := by simpa using Fintype.sum_pow_mul_eq_add_pow (Fin 256) (δ ^ 7) ((1 / 4) ^ 8)
/-- A guess of the high bits, at any offset. -/
theorem guessed (p' : Fin (8 * 256) → PMF ℤ) (o : Pair) (g : Mat → Vec 8 (Fin 1024)) {e : ℝ≥0∞} (h0 : e ≠ 0) (h1 : e ≠ ⊤) :
    mean (unif Mat) (fun A => mean (indep₂ p p') fun s => ind (high (image A (s + o)) = g A)) ≤ e + e⁻¹ * (δ ^ 7 + (1 / 4) ^ 8) ^ 256 := by
  refine (mean_mono _ fun A _ => le_of_sq (sq_le_pair _ _ (fun a b : Pair => Small (A.app (modq a.1 - modq b.1) + (modq a.2 - modq b.2))) fun a b ha hb => ?_) h0 h1).trans ?_
  · convert small_of_high (ha.trans hb.symm) using 1
    rw [Common.image_add, Common.image_add, add_sub_add_right_eq_sub, image, image, app_sub]; abel
  · rw [mean_add, mean_const, mean_mul, mean_comm]
    gcongr
    refine mean_le _ fun b _ => ?_
    rw [mean_comm, mean_indep₂, mean_comm]
    exact mean_le _ fun a _ => clash p hp (modq b.1) (modq a - modq b.2)
omit hp

/-- The masses at the four neighbours of a point, against its own. -/
theorem neighbours {σ : ℝ} (hσ : 0.7 ≤ σ) (y : ℝ) : 1.75446 * rho σ y ≤ ∑ j ∈ ({0, 1, -1, 2, -2} : Finset ℤ), rho σ (y + j) := by
  have s0 : 0 < σ := by linarith
  have one (j : ℝ) : 2 * Real.exp (-j ^ 2 / (2 * σ ^ 2)) * rho σ y ≤ rho σ (y + j) + rho σ (y + -j) := by
    have e (j : ℝ) : rho σ (y + j) = Real.exp (-j ^ 2 / (2 * σ ^ 2)) * rho σ y * Real.exp (-(y * j / σ ^ 2)) := by
      rw [rho, rho, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    rw [e, e, neg_sq, mul_neg, neg_div (σ ^ 2), neg_neg]
    nlinarith [Real.add_one_le_exp (y * j / σ ^ 2), Real.add_one_le_exp (-(y * j / σ ^ 2)), mul_pos (Real.exp_pos (-j ^ 2 / (2 * σ ^ 2))) (rho_pos σ y)]
  have a : 0.36037 ≤ Real.exp (-1 ^ 2 / (2 * σ ^ 2)) := by
    have b : -1.020409 ≤ -1 ^ 2 / (2 * σ ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    refine le_trans ?_ (Real.exp_le_exp.2 b)
    rw [show (-1.020409 : ℝ) = -1 + -0.020409 by norm_num, Real.exp_add]
    nlinarith [Real.exp_neg_one_gt_d9, Real.add_one_le_exp (-0.020409)]
  have b : 0.36037 ^ 4 ≤ Real.exp (-2 ^ 2 / (2 * σ ^ 2)) := by
    rw [show -2 ^ 2 / (2 * σ ^ 2) = (4 : ℕ) * (-1 ^ 2 / (2 * σ ^ 2)) by push_cast; ring, Real.exp_nat_mul]; gcongr
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  push_cast
  rw [add_zero]
  nlinarith [one 1, one 2, mul_le_mul_of_nonneg_right a (rho_pos σ y).le, mul_le_mul_of_nonneg_right b (rho_pos σ y).le, rho_pos σ y]
/-- No residue has a mass above 0.570. -/
theorem residue {σ : ℝ} (hσ : 0.7 ≤ σ) (u : ℝ) (c : Fq) : mean (gauss σ u) (fun x => ind ((x : Fq) = c)) ≤ .ofReal 0.570 := by
  have s0 : σ ≠ 0 := by intro e; norm_num [e] at hσ
  let J : Finset ℤ := {0, 1, -1, 2, -2}
  have apart (x : ℤ) : ∑ j ∈ J, ind ((x : Fq) = c + j) ≤ 1 := by
    by_cases h : ∃ j ∈ J, (x : Fq) = c + j
    · obtain ⟨j, hj, e⟩ := h
      rw [sum_eq_single_of_mem j hj fun i hi ne => ind_neg fun e' => ne ((by decide +kernel : ∀ i ∈ J, ∀ j ∈ J, (i : Fq) = j → i = j) i hi j hj (add_left_cancel (e'.symm.trans e)))]
      exact ind_le_one _
    · rw [sum_eq_zero fun j hj => ind_neg fun e => h ⟨j, hj, e⟩]; exact zero_le
  have shift (j : ℤ) : mean (gauss σ u) (fun x => ind ((x : Fq) = c + j)) = ∑' x, gauss σ u (x + j) * ind ((x : Fq) = c) := by
    rw [mean, ← (Equiv.addRight j).tsum_eq]; simp
  have all : .ofReal 1.75446 * mean (gauss σ u) (fun x => ind ((x : Fq) = c)) ≤ 1 := by
    refine le_trans ?_ ((mean_sum J (gauss σ u) _).symm.trans_le (mean_le_one _ apart))
    simp only [shift]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, mean, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← sum_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have t := (theta_pos' s0 u).le
    simp only [gauss_apply s0]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (rho_pos ..).le t, ← sum_div, ← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((neighbours hσ _).trans_eq (sum_congr rfl fun j _ => ?_)) t)
    push_cast; rw [add_sub_right_comm]
  calc _ ≤ .ofReal 0.570 * (.ofReal 1.75446 * mean (gauss σ u) fun x => ind ((x : Fq) = c)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num))
    _ ≤ _ := mul_le_of_le_one_right' all

end Glaze.Game.Joined.Groups.Clash
