import Graupel.Proof.Rejection.KhinMom
open Graupel.Rejection.Abstract

open Matrix Finset
open scoped Nat

namespace Mldsa.LawG.Khin

variable {κ : Type} [Fintype κ] [DecidableEq κ] {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq κ] in
theorem chebyshev (b f g : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (h : ∀ i l, 0 ≤ (f i - f l) * (g i - g l)) :
    (∑ i, b i * f i) * (∑ i, b i * g i) ≤ (∑ i, b i) * ∑ i, b i * (f i * g i) := by
  have h0 : 0 ≤ ∑ i, ∑ l, b i * b l * ((f i - f l) * (g i - g l)) :=
    sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hb i) (hb l)) (h i l)
  have e : ∑ i, ∑ l, b i * b l * ((f i - f l) * (g i - g l)) =
      (∑ i, b i * (f i * g i)) * (∑ i, b i) + (∑ i, b i) * (∑ i, b i * (f i * g i))
        - (∑ i, b i * f i) * (∑ i, b i * g i) - (∑ i, b i * g i) * (∑ i, b i * f i) := by
    simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [e] at h0; linarith

theorem sub_pow_eq (y t : ℝ) (k : ℕ) :
    (y + t) ^ k = y ^ k + t * ∑ j ∈ range k, (y + t) ^ j * y ^ (k - 1 - j) := by
  have := (Commute.all (y + t) y).geom_sum₂_mul k
  rw [add_sub_cancel_left] at this
  linarith

theorem rank_one_pow {M : Matrix κ κ ℝ} (D : Sp M) (u : κ → ℝ) {s μ c : ℝ} (hs : 0 ≤ s)
    (hμ : u ⬝ᵥ u ≤ μ) (hc : ∀ i, 0 ≤ D.lam i + c) (k : ℕ) :
    u ⬝ᵥ ((M + c • (1 : Matrix κ κ ℝ) + s • vecMulVec u u) ^ k *ᵥ u) ≤
      ∑ i, D.co u i ^ 2 * (D.lam i + c + s * μ) ^ k := by
  have hμ0 : 0 ≤ μ := le_trans (by rw [← D.sum_co]; positivity) hμ
  have ht : 0 ≤ s * μ := mul_nonneg hs hμ0
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [renewal]
    simp only [D.quad_shift]
    have e : ∑ i, D.co u i ^ 2 * (D.lam i + c + s * μ) ^ k =
        ∑ i, D.co u i ^ 2 * (D.lam i + c) ^ k + s * ∑ j ∈ range k, μ *
          ∑ i, D.co u i ^ 2 * ((D.lam i + c + s * μ) ^ j * (D.lam i + c) ^ (k - 1 - j)) := by
      simp only [mul_sum]
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sub_pow_eq (D.lam i + c) (s * μ) k, mul_add, mul_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) hs)
    have hm : 0 ≤ ∑ i, D.co u i ^ 2 * (D.lam i + c) ^ (k - 1 - j) :=
      sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hc i) _)
    refine (mul_le_mul_of_nonneg_right (ih j (mem_range.1 hj)) hm).trans ?_
    refine (chebyshev _ _ _ (fun i => sq_nonneg _) fun i l => ?_).trans ?_
    · rcases le_total (D.lam i) (D.lam l) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.2 (pow_le_pow_left₀ (add_nonneg (hc i) ht) (by linarith) _))
          (sub_nonpos.2 (pow_le_pow_left₀ (hc i) (by linarith) _))
      · exact mul_nonneg
          (sub_nonneg.2 (pow_le_pow_left₀ (add_nonneg (hc l) ht) (by linarith) _))
          (sub_nonneg.2 (pow_le_pow_left₀ (hc l) (by linarith) _))
    · rw [D.sum_co]
      exact mul_le_mul_of_nonneg_right hμ (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
        (mul_nonneg (pow_nonneg (add_nonneg (hc i) ht) _) (pow_nonneg (hc i) _)))

omit [DecidableEq κ] in
theorem hasSum_exp (b x : κ → ℝ) (θ : ℝ) :
    HasSum (fun k : ℕ => θ ^ k / k ! * ∑ i, b i * x i ^ k) (∑ i, b i * Real.exp (θ * x i)) := by
  simp only [mul_sum]
  refine hasSum_sum fun i _ => ?_
  have := (NormedSpace.expSeries_div_hasSum_exp (θ * x i)).mul_left (b i)
  rw [← Real.exp_eq_exp_ℝ] at this
  have e : (fun k : ℕ => θ ^ k / k ! * (b i * x i ^ k)) = fun k => b i * ((θ * x i) ^ k / k !) := by
    funext k; rw [mul_pow]; ring
  rw [e]; exact this

theorem rank_one_exp {M P : Matrix κ κ ℝ} (DM : Sp M) (DP : Sp P) (u : κ → ℝ) {s μ θ : ℝ}
    (hP : P = M + s • vecMulVec u u) (hs : 0 ≤ s) (hμ : u ⬝ᵥ u ≤ μ) (hθ : 0 ≤ θ) :
    ∑ i, DP.co u i ^ 2 * Real.exp (θ * DP.lam i) ≤
      Real.exp (θ * (s * μ)) * ∑ i, DM.co u i ^ 2 * Real.exp (θ * DM.lam i) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, 0 ≤ DM.lam i + c := ⟨∑ i, |DM.lam i|, fun i => by
    have := single_le_sum (f := fun i => |DM.lam i|) (fun j _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (DM.lam i)
    linarith⟩
  have h := hasSum_le (fun k => ?_) (hasSum_exp (fun i => DP.co u i ^ 2) (fun i => DP.lam i + c) θ)
    (hasSum_exp (fun i => DM.co u i ^ 2) (fun i => DM.lam i + c + s * μ) θ)
  · have e1 : ∑ i, DP.co u i ^ 2 * Real.exp (θ * (DP.lam i + c)) =
        Real.exp (θ * c) * ∑ i, DP.co u i ^ 2 * Real.exp (θ * DP.lam i) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_add, Real.exp_add]; ring
    have e2 : ∑ i, DM.co u i ^ 2 * Real.exp (θ * (DM.lam i + c + s * μ)) = Real.exp (θ * c) *
        (Real.exp (θ * (s * μ)) * ∑ i, DM.co u i ^ 2 * Real.exp (θ * DM.lam i)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos _)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← DP.quad_shift]
    have : P + c • (1 : Matrix κ κ ℝ) = M + c • (1 : Matrix κ κ ℝ) + s • vecMulVec u u := by
      rw [hP]; abel
    rw [this]
    exact rank_one_pow DM u hs hμ hc k

theorem tanh_step {p m x : ℝ} (h : p ≤ Real.exp (2 * x) * m) :
    p - m ≤ Real.sinh x / Real.cosh x * (p + m) := by
  have hc := Real.cosh_pos x
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (-x) * p ≤ Real.exp x * m := by
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le
    rwa [← mul_assoc, ← Real.exp_add, show -x + 2 * x = x by ring] at this
  nlinarith

theorem mgf_le {u : α → κ → ℝ} (hu : Frame u) {μ : ℝ} (hμ0 : 0 < μ) (hμ : ∀ a, u a ⬝ᵥ u a ≤ μ)
    (D : ∀ η : α → Bool, Sp (X u (sign η))) {θ : ℝ} (hθ : 0 ≤ θ) :
    average (fun η => ∑ i, Real.exp (θ * (D η).lam i)) ≤
      Fintype.card κ * Real.cosh (θ * μ) ^ (1 / μ) := by
  let f : ℝ → ℝ := fun t => average fun η => ∑ i, Real.exp (t * (D η).lam i)
  let f' : ℝ → ℝ := fun t => average fun η => ∑ i, (D η).lam i * Real.exp (t * (D η).lam i)
  have hf : ∀ t, HasDerivAt f (f' t) t := fun t => by
    refine HasDerivAt.div_const (HasDerivAt.fun_sum fun η _ => HasDerivAt.fun_sum fun i _ => ?_) _
    have := ((hasDerivAt_id t).mul_const ((D η).lam i)).exp
    simpa [mul_comm] using this
  have hle : ∀ t, 0 ≤ t → f' t ≤ Real.sinh (t * μ) / Real.cosh (t * μ) * f t := fun t ht => by
    have e1 : f' t = ∑ a, average fun η =>
        sign η a * ∑ i, (D η).co (u a) i ^ 2 * Real.exp (t * (D η).lam i) := by
      rw [← avg_sum]; simp only [f']; congr 1; funext η; rw [tr_mul_eq]
    have e2 : f t = ∑ a, average fun η => ∑ i, (D η).co (u a) i ^ 2 * Real.exp (t * (D η).lam i) := by
      rw [← avg_sum]; simp only [f]; congr 1; funext η; rw [← tr_eq hu]
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun a _ => avg_sgn_le a _ _ _ fun η => tanh_step ?_
    have := rank_one_exp (D (Function.update η a false)) (D (Function.update η a true)) (u a)
      (X_update u η a) (by norm_num) (hμ a) ht
    rwa [show t * (2 * μ) = 2 * (t * μ) by ring] at this
  let g : ℝ → ℝ := fun t => f t * Real.exp (-(Real.log (Real.cosh (t * μ)) / μ))
  have hg : ∀ t, HasDerivAt g ((f' t - Real.sinh (t * μ) / Real.cosh (t * μ) * f t) *
      Real.exp (-(Real.log (Real.cosh (t * μ)) / μ))) t := fun t => by
    have h1 := ((((hasDerivAt_id t).mul_const μ).cosh.log (Real.cosh_pos _).ne').div_const μ).neg.exp
    have h2 := (hf t).mul h1
    refine h2.congr_deriv ?_
    have := Real.cosh_pos (t * μ)
    simp only [id, Pi.neg_apply]
    field_simp
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hg t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle t (le_of_lt ht))) (Real.exp_pos _).le
  have h0 : g θ ≤ g 0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hθ) hθ
  have hg0 : g 0 = Fintype.card κ := by simp [g, f, avg_const]
  rw [hg0] at h0
  have e : Real.cosh (θ * μ) ^ (1 / μ) = Real.exp (Real.log (Real.cosh (θ * μ)) / μ) := by
    rw [Real.rpow_def_of_pos (Real.cosh_pos _)]; congr 1; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (Real.log (Real.cosh (θ * μ)) / μ)).le
  simp only [g] at this
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this

theorem pow_le_exp {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) {K : ℕ} (hK : 1 ≤ K) :
    x ^ K ≤ ((K : ℝ) / (Real.exp 1 * θ)) ^ K * Real.exp (θ * x) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : θ * x / K ≤ Real.exp (θ * x / K - 1) := by
    have := Real.add_one_le_exp (θ * x / K - 1); linarith
  have h2 : x ≤ (K : ℝ) / (Real.exp 1 * θ) * Real.exp (θ * x / K) := by
    rw [Real.exp_sub] at h1
    have he := Real.exp_pos 1
    rw [div_le_div_iff₀ hK0 he] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  refine (pow_le_pow_left₀ hx h2 K).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2; field_simp

def negAll : (α → Bool) ≃ (α → Bool) :=
  Function.Involutive.toPerm (fun η a => !η a) fun η => by funext a; simp

def negSp (u : α → κ → ℝ) (η : α → Bool) (D : Sp (X u (sign (negAll η)))) : Sp (X u (sign η)) where
  V := D.V
  lam := fun i => -D.lam i
  VtV := D.VtV
  VVt := D.VVt
  eq := by
    have h1 : X u (sign η) = -X u (sign (negAll η)) := by
      ext i j
      simp only [X, of_apply, Matrix.neg_apply, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      have : negAll η a = !η a := rfl
      simp only [sign, this]
      cases η a <;> simp
    have h2 : diagonal (fun i => -D.lam i) = -diagonal D.lam := by rw [diagonal_neg]
    rw [h2, Matrix.mul_neg, Matrix.neg_mul, ← D.eq, ← h1]

theorem tropp_frame {u : α → κ → ℝ} (hu : Frame u) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : ∀ a, u a ⬝ᵥ u a ≤ μ) {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 < θ) :
    average (fun η => opn (X u (sign η)) ^ K) ≤
      2 * (Fintype.card κ : ℝ) * ((K : ℝ) / (Real.exp 1 * θ)) ^ K * Real.cosh (θ * μ) ^ (1 / μ) := by
  have h1 := mgf_le hu hμ0 hμ (spX u) hθ.le
  have h2 := mgf_le hu hμ0 hμ (fun η => negSp u η (spX u (negAll η))) hθ.le
  have h3 : average (fun η => ∑ i, Real.exp (θ * (negSp u η (spX u (negAll η))).lam i)) =
      average (fun η => ∑ i, Real.exp (θ * -(spX u η).lam i)) :=
    avg_equiv negAll fun η => ∑ i, Real.exp (θ * -(spX u η).lam i)
  rw [h3] at h2
  have hc : 0 ≤ ((K : ℝ) / (Real.exp 1 * θ)) ^ K := by positivity
  calc _ ≤ average (fun η => ((K : ℝ) / (Real.exp 1 * θ)) ^ K *
        (∑ i, Real.exp (θ * (spX u η).lam i) + ∑ i, Real.exp (θ * -(spX u η).lam i))) := by
        refine avg_mono fun η => ((spX u η).opn_pow_le hK).trans ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_le_sum fun i _ => (pow_le_exp (abs_nonneg _) hθ hK).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hc
        rcases abs_cases ((spX u η).lam i) with h | h <;> rw [h.1]
        · exact le_add_of_nonneg_right (Real.exp_pos _).le
        · exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ ≤ _ := by
        rw [avg_mul, avg_add]
        have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
        linarith

end Mldsa.LawG.Khin
