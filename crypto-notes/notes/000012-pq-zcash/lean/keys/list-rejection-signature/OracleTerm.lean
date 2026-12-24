import ListRejection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Oracle term by Hoeffding's inequality, and the two oracle hops for any signer whose
trial reads one oracle point (a whole list) on an adaptively chosen slice. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking
variable {W J Λ : Type*} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]

theorem mgf1 (c : Λ → ℝ) (β : ℝ) (h0 : ∑ l, unif Λ l * c l = 0) (hb : ∀ l, |c l| ≤ β) :
    ∑ l, unif Λ l * Real.exp (c l) ≤ Real.exp (β ^ 2 / 2) := by
  have hU : IsLaw (unif Λ) := unif_isLaw
  refine le_trans ?_ (Real.cosh_le_exp_half_sq β)
  calc _ ≤ ∑ l, unif Λ l * (Real.cosh β + c l * (Real.sinh β / β)) := sum_le_sum fun l _ => by
        refine mul_le_mul_of_nonneg_left ?_ (hU.nonneg l)
        rcases ((abs_nonneg _).trans (hb l)).eq_or_lt with e | e
        · have : c l = 0 := abs_nonpos_iff.mp (e ▸ hb l)
          simp [this, ← e]
        · have := Real.exp_mul_le_cosh_add_mul_sinh (t := c l / β)
            (by rw [abs_div, abs_of_pos e, div_le_one e]; exact hb l) β
          rw [div_mul_cancel₀ _ e.ne'] at this
          exact this.trans (le_of_eq (by ring))
    _ = _ := by simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, h0, hU.sum]; ring

theorem unif_prod {I : Type*} [Fintype I] [DecidableEq I] (F : I → Λ → ℝ) :
    ∑ H : I → Λ, unif (I → Λ) H * ∏ i, F i (H i) = ∏ i, ∑ l, unif Λ l * F i l := by
  rw [prod_univ_sum]
  simp [unif, prod_mul_distrib]

theorem mgf_slice (c : W → Λ → ℝ) (β : W → ℝ) (h0 : ∀ w, ∑ l, unif Λ l * c w l = 0)
    (hb : ∀ w l, |c w l| ≤ β w) (i : J) :
    ∑ H, unif (W × J → Λ) H * Real.exp (∑ w, c w (H (w, i))) ≤ Real.exp ((∑ w, β w ^ 2) / 2) := by
  have hU : IsLaw (unif Λ) := unif_isLaw
  have e := unif_prod (I := W × J) (fun p l => if p.2 = i then Real.exp (c p.1 l) else 1)
  simp only [Fintype.prod_prod_type, prod_ite_eq', mem_univ, ite_true] at e
  simp only [Real.exp_sum, sum_div]
  rw [e]
  refine prod_le_prod₀ (fun w _ => prod_nonneg fun x _ => sum_nonneg fun l _ =>
    mul_nonneg (hU.nonneg l) (by split_ifs <;> positivity)) fun w _ => ?_
  rw [prod_eq_single i (fun x _ hx => by simp only [hx, ite_false, mul_one, hU.sum]) (by simp)]
  simpa using mgf1 (c w) (β w) (h0 w) (hb w)

/-- E_H max_j |sum_w b(w, H(w,j)) - mean| ≤ sqrt(2 ln(2|J|) sum β^2) for 0 ≤ b(w,.) ≤ β_w -/
theorem dev_hoeff (b : W → Λ → ℝ) (β : W → ℝ) (h0 : ∀ w l, 0 ≤ b w l) (h1 : ∀ w l, b w l ≤ β w)
    (j : (W × J → Λ) → J) :
    ∑ H, unif (W × J → Λ) H * |∑ w, b w (H (w, j H)) - ∑ w, ∑ l, unif Λ l * b w l|
      ≤ Real.sqrt (2 * Real.log (2 * Fintype.card J) * ∑ w, β w ^ 2) := by
  have hU : IsLaw (unif Λ) := unif_isLaw
  have hH : IsLaw (unif (W × J → Λ)) := unif_isLaw
  set c : W → Λ → ℝ := fun w l => b w l - ∑ l, unif Λ l * b w l with hc
  have c0 : ∀ w, ∑ l, unif Λ l * c w l = 0 := fun w => by
    simp only [hc, mul_sub, sum_sub_distrib, ← sum_mul, hU.sum]; ring
  have c1 : ∀ w l, |c w l| ≤ β w := fun w l => by
    have l0 : 0 ≤ ∑ l, unif Λ l * b w l := sum_nonneg fun _ _ => mul_nonneg (hU.nonneg _) (h0 _ _)
    have u : ∑ l, unif Λ l * b w l ≤ ∑ l, unif Λ l * β w :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h1 _ _) (hU.nonneg _)
    rw [← sum_mul, hU.sum] at u
    rw [abs_le]; simp only [hc]; constructor <;> linarith [h0 w l, h1 w l]
  simp only [← sum_sub_distrib]
  change ∑ H, unif (W × J → Λ) H * |∑ w, c w (H (w, j H))| ≤ _
  set m := ∑ H, unif (W × J → Λ) H * |∑ w, c w (H (w, j H))| with hm
  set V := ∑ w, β w ^ 2 with hV
  have hN : (0 : ℝ) < 2 * Fintype.card J := by positivity
  have V0 : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have mg : ∀ (t : ℝ) (i : J), ∑ H, unif (W × J → Λ) H * Real.exp (t * ∑ w, c w (H (w, i)))
      ≤ Real.exp (t ^ 2 * V / 2) := fun t i => by
    have := mgf_slice (fun w l => t * c w l) (fun w => |t| * β w)
      (fun w => by simp only [mul_left_comm _ t, ← mul_sum, c0, mul_zero])
      (fun w l => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (c1 w l) (abs_nonneg t)) i
    simpa only [← mul_sum, mul_pow, sq_abs] using this
  have key : ∀ t : ℝ, t * m ≤ Real.log (2 * Fintype.card J) + t ^ 2 * V / 2 := fun t => by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hN]
    calc Real.exp (t * m) = ∑ H, unif (W × J → Λ) H *
          (Real.exp (t * m) * (t * |∑ w, c w (H (w, j H))| - t * m + 1)) := by
          simp only [mul_left_comm _ (Real.exp (t * m)), ← mul_sum]
          simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm _ t, ← mul_sum,
            ← sum_mul, hH.sum, ← hm]
          ring
      _ ≤ ∑ H, unif (W × J → Λ) H * ∑ i : J, (Real.exp (t * ∑ w, c w (H (w, i)))
            + Real.exp (-t * ∑ w, c w (H (w, i)))) := sum_le_sum fun H _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg H)
          refine le_trans ?_ (single_le_sum (f := fun i : J => Real.exp (t * ∑ w, c w (H (w, i)))
            + Real.exp (-t * ∑ w, c w (H (w, i)))) (fun _ _ => by positivity) (mem_univ (j H)))
          refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, add_sub_cancel]
          rcases abs_choice (∑ w, c w (H (w, j H))) with e | e <;> rw [e]
          · exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [mul_neg, neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ ≤ ∑ _i : J, (Real.exp (t ^ 2 * V / 2) + Real.exp (t ^ 2 * V / 2)) := by
          simp only [mul_sum (s := (univ : Finset J))]
          rw [sum_comm]
          refine sum_le_sum fun i _ => ?_
          simp only [mul_add, sum_add_distrib]
          exact add_le_add (mg t i) (by simpa only [neg_sq] using mg (-t) i)
      _ = _ := by simp; ring
  apply Real.le_sqrt_of_sq_le
  have := discrim_le_zero (a := V / 2) (b := -m) (c := Real.log (2 * Fintype.card J)) fun t => by
    nlinarith [key t]
  unfold discrim at this; nlinarith

variable {N : Type*} [Fintype N]

theorem sum_sq_col (a : N → W) (D : N → ℝ) : ∑ w, (∑ y, D y * ind (a y) w) ^ 2 = colp a D := by
  simp only [sq, sum_mul_sum, colp]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y' _ => ?_
  rw [sum_eq_single (a y') (fun w _ hw => by simp [ind, hw.symm]) (by simp)]
  simp only [ind, ite_true]; ring

/-- R(χ) = sqrt(2 ln(2 N_J) χ) -/
noncomputable def devR (J : Type*) [Fintype J] (χ : ℝ) : ℝ := Real.sqrt (2 * Real.log (2 * Fintype.card J) * χ)

theorem log_nonneg' : 0 ≤ 2 * Real.log (2 * Fintype.card J) := by
  have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  exact mul_nonneg zero_le_two (Real.log_nonneg (by linarith))

theorem dev_dom (b : W → Λ → ℝ) (a : N → W) (D : N → ℝ) (κ χ : ℝ) (hκ : 0 ≤ κ) (hχ : colp a D ≤ χ)
    (h0 : ∀ w l, 0 ≤ b w l) (h1 : ∀ w l, b w l ≤ κ * ∑ y, D y * ind (a y) w) (j : (W × J → Λ) → J) :
    ∑ H, unif (W × J → Λ) H * |∑ w, b w (H (w, j H)) - ∑ w, ∑ l, unif Λ l * b w l| ≤ κ * devR J χ := by
  refine (dev_hoeff b _ h0 h1 j).trans ?_
  simp only [mul_pow, ← mul_sum, sum_sq_col]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hχ log_nonneg')) hκ

theorem dev_pH (a : N → W) (D : N → ℝ) (acc : N → Λ → ℝ) (χ : ℝ) (hχ : colp a D ≤ χ)
    (hD : ∀ y, 0 ≤ D y) (h0 : ∀ y c, 0 ≤ acc y c) (h1 : ∀ y c, acc y c ≤ 1) (j : (W × J → Λ) → J) :
    ∑ H, unif (W × J → Λ) H * |pH (fun y => (a y, j H)) D acc H - pbar D acc| ≤ devR J χ := by
  have := dev_dom (fun w l => ∑ y, D y * ind (a y) w * acc y l) a D 1 χ zero_le_one hχ
    (fun w l => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hD y) (ind_nonneg _ _)) (h0 _ _))
    (fun w l => by
      rw [one_mul]
      exact sum_le_sum fun y _ => mul_le_of_le_one_right (mul_nonneg (hD y) (ind_nonneg _ _)) (h1 _ _)) j
  rw [one_mul] at this
  refine le_trans (le_of_eq (sum_congr rfl fun H _ => ?_)) this
  congr 3
  · rw [sum_comm]; simp [pH, ind]
  · rw [sum_comm]
    simp only [pbar, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp [ind]; ring

/-- a signer: r ~ ρ, rk r, trial kernel κ (Pr[release index a | y, list]), released data out,
and a reference normaliser n used only in the proof and the bound -/
structure Sgn (Ω Y N Λ A V : Type*) where
  ρ : Ω → ℝ
  rk : Ω → Y
  κ : Ω → N → Λ → A → ℝ
  out : Ω → N → Λ → A → V
  n : Ω → ℝ

namespace Sgn
variable {Ω Y A V : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y] [Fintype A] [Fintype V]
  (S : Sgn Ω Y N Λ A V) (P : N → ℝ) (cmt : Y → N → W) (wOf : Y → V → W)

def acc (r : Ω) (y : N) (l : Λ) : ℝ := ∑ a, S.κ r y l a

/-- real run under the fixed oracle H; list = H(mu, slice), slice = any function of (H, rk) -/
noncomputable def real (j : (W × J → Λ) → Y → J) (φ : Y → V → (W × J → Λ) → ℝ) : ℝ :=
  ∑ r, S.ρ r * ∑ H, unif (W × J → Λ) H * ∑ x : N × A,
    P x.1 * S.κ r x.1 (H (cmt (S.rk r) x.1, j H (S.rk r))) x.2
      / (∑ x : N × A, P x.1 * S.κ r x.1 (H (cmt (S.rk r) x.1, j H (S.rk r))) x.2) *
    φ (S.rk r) (S.out r x.1 (H (cmt (S.rk r) x.1, j H (S.rk r))) x.2) H

noncomputable def law : Y × Λ × V → ℝ :=
  push (fun x : Ω × (N × A) × Λ => (S.rk x.1, x.2.2, S.out x.1 x.2.1.1 x.2.2 x.2.1.2))
    fun x => S.ρ x.1 * (unif Λ x.2.2 * (P x.2.1.1 * S.κ x.1 x.2.1.1 x.2.2 x.2.1.2 / S.n x.1))

theorem sum_law (Ψ : Y × Λ × V → ℝ) : ∑ v, S.law P v * Ψ v = ∑ r, S.ρ r * ∑ x : N × A, ∑ l,
    unif Λ l * (P x.1 * S.κ r x.1 l x.2 / S.n r) * Ψ (S.rk r, l, S.out r x.1 l x.2) := by
  rw [law, sum_push, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_sum, mul_assoc]

structure OK (n0 : ℝ) : Prop where
  ρ0 : ∀ r, 0 ≤ S.ρ r
  ρ1 : ∑ r, S.ρ r ≤ 1
  P0 : ∀ y, 0 ≤ P y
  κ0 : ∀ r y l a, 0 ≤ S.κ r y l a
  κ1 : ∀ r y l, ∑ a, S.κ r y l a ≤ 1
  pos : 0 < n0
  n : ∀ r, n0 ≤ S.n r
  commit : ∀ r y l a, wOf (S.rk r) (S.out r y l a) = cmt (S.rk r) y

noncomputable def mid (l : Y × Λ × V → ℝ) (j : (W × J → Λ) → Y → J) (φ : Y → V → (W × J → Λ) → ℝ) : ℝ :=
  ∑ H, unif (W × J → Λ) H * ∑ v, l v *
    (Fintype.card Λ * ind (H (wOf v.1 v.2.2, j H v.1)) v.2.1 * φ v.1 v.2.2 H)

/-- E_r |pbar(r) - n(r)| / n(r) -/
noncomputable def off : ℝ := ∑ r, S.ρ r * (|pbar P (S.acc r) - S.n r| / S.n r)

variable {S P cmt wOf} {n0 χ : ℝ}

theorem realA_mid_close (h : S.OK P cmt wOf n0) (hχ : ∀ rk, colp (cmt rk) P ≤ χ) (j : (W × J → Λ) → Y → J)
    (φ : Y → V → (W × J → Λ) → ℝ) (hφ : ∀ a b c, |φ a b c| ≤ 1 / 2) :
    |S.real P cmt j φ - mid wOf (S.law P) j φ| ≤ (1 / 2) * (devR J χ / n0) + (1 / 2) * S.off P := by
  have hH : IsLaw (unif (W × J → Λ)) := unif_isLaw
  have hN : (Fintype.card Λ : ℝ) ≠ 0 := by positivity
  have h0 := h.pos
  have R0 : 0 ≤ devR J χ := Real.sqrt_nonneg _
  have e : mid wOf (S.law P) j φ = ∑ r, S.ρ r * ∑ H, unif (W × J → Λ) H * ∑ x : N × A,
      P x.1 * S.κ r x.1 (H (cmt (S.rk r) x.1, j H (S.rk r))) x.2 / S.n r *
      φ (S.rk r) (S.out r x.1 (H (cmt (S.rk r) x.1, j H (S.rk r))) x.2) H := by
    simp only [mid, sum_law, h.commit]
    simp only [mul_sum (s := (univ : Finset Ω)), mul_sum (s := (univ : Finset (W × J → Λ)))]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun H _ => ?_
    rw [mul_left_comm]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (H (cmt (S.rk r) x.1, j H (S.rk r))) (fun b _ hb => by simp [ind, hb.symm]) (by simp)]
    simp only [ind, ite_true, unif]; field_simp
  rw [e, real, ← sum_sub_distrib]
  calc _ ≤ ∑ r, S.ρ r * ((1 / 2) * (devR J χ / n0) + (1 / 2) * (|pbar P (S.acc r) - S.n r| / S.n r)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (h.ρ0 r)]
        refine mul_le_mul_of_nonneg_left ?_ (h.ρ0 r)
        have hn : 0 < S.n r := h0.trans_le (h.n r)
        have dv := dev_pH (cmt (S.rk r)) P (S.acc r) χ (hχ _) h.P0
          (fun y l => sum_nonneg fun a _ => h.κ0 _ _ _ _) (h.κ1 r) (fun H => j H (S.rk r))
        rw [← sum_sub_distrib]
        calc _ ≤ ∑ H, unif (W × J → Λ) H * ((1 / 2) * (
              |pH (fun y => (cmt (S.rk r) y, j H (S.rk r))) P (S.acc r) H - pbar P (S.acc r)| / n0)
              + (1 / 2) * (|pbar P (S.acc r) - S.n r| / S.n r)) := by
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg (hH.nonneg H)]
              refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg H)
              refine ((test_le_tv _ _ _ fun x => hφ _ _ _).trans (tv_rescale (fun x : N × A =>
                P x.1 * S.κ r x.1 (H (cmt (S.rk r) x.1, j H (S.rk r))) x.2) _
                (fun x => mul_nonneg (h.P0 _) (h.κ0 _ _ _ _)) hn)).trans ?_
              rw [← mul_add]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) h0 (h.n r)) le_rfl)
              rw [← add_div]
              refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (abs_sub_le _ _ _)) hn.le
              simp only [pH, acc, Fintype.sum_prod_type, mul_sum]
          _ ≤ _ := by
              simp only [mul_add, sum_add_distrib, ← sum_mul, hH.sum, one_mul]
              refine add_le_add ?_ le_rfl
              simp only [mul_left_comm _ (1 / 2 : ℝ), ← mul_sum, ← mul_div_assoc (unif _ _), ← sum_div]
              gcongr
    _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]
        refine add_le_add (mul_le_of_le_one_left (by positivity) h.ρ1) (le_of_eq ?_)
        rw [off, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem mid_weight_close (l l' : Y × Λ × V → ℝ) (κ : Y → ℝ) (hκ : ∀ rk, 0 ≤ κ rk) (hχ : ∀ rk, colp (cmt rk) P ≤ χ)
    (hdom : ∀ rk x w, Fintype.card Λ * ∑ v, |l (rk, x, v) - l' (rk, x, v)| * ind (wOf rk v) w
      ≤ κ rk * ∑ y, P y * ind (cmt rk y) w)
    (j : (W × J → Λ) → Y → J) (φ : Y → V → (W × J → Λ) → ℝ) (hφ : ∀ a b c, |φ a b c| ≤ 1 / 2) :
    |mid wOf l j φ - mid wOf l' j φ| ≤ tv l l' + (1 / 2) * ((∑ rk, κ rk) * devR J χ) := by
  have hH : IsLaw (unif (W × J → Λ)) := unif_isLaw
  have hN : (0 : ℝ) < Fintype.card Λ := by positivity
  set b : Y → W → Λ → ℝ := fun rk w x =>
    Fintype.card Λ * ∑ v, |l (rk, x, v) - l' (rk, x, v)| * ind (wOf rk v) w with hb
  have dv : ∀ rk, ∑ H, unif (W × J → Λ) H * ∑ w, b rk w (H (w, j H rk))
      ≤ ∑ x : Λ × V, |l (rk, x) - l' (rk, x)| + κ rk * devR J χ := fun rk => by
    have d1 := dev_dom (b rk) (cmt rk) P (κ rk) χ (hκ rk) (hχ rk) (fun w x => mul_nonneg hN.le
      (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (ind_nonneg _ _))) (fun w x => hdom rk x w)
      (fun H => j H rk)
    have d4 : ∑ w, ∑ x, unif Λ x * b rk w x = ∑ x : Λ × V, |l (rk, x) - l' (rk, x)| := by
      rw [sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      simp only [hb, unif, ← mul_assoc, one_div_mul_cancel hN.ne', one_mul]
      rw [sum_comm]; simp [ind]
    have d5 := (sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hH.nonneg H)).trans d1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hH.sum, d4] at d5
    linarith
  unfold mid
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ H, unif (W × J → Λ) H * ∑ rk, (1 / 2) * ∑ w, b rk w (H (w, j H rk)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hH.nonneg H)]
        refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg H)
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun rk _ => ?_
        simp only [hb, mul_sum]
        rw [Fintype.sum_prod_type_right]
        conv_rhs => rw [sum_comm]
        refine sum_le_sum fun v _ => ?_
        rw [sum_eq_single (H (wOf rk v, j H rk)) (fun x _ hx => by simp [ind, hx.symm]) (by simp),
          sum_eq_single (wOf rk v) (fun x _ hx => by simp [ind, hx.symm]) (by simp)]
        simp only [ind, ite_true, mul_one]
        rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hN]
        have := mul_le_mul_of_nonneg_left (hφ rk v H) (mul_nonneg hN.le
          (abs_nonneg (l (rk, H (wOf rk v, j H rk), v) - l' (rk, H (wOf rk v, j H rk), v))))
        linarith
    _ = ∑ rk, (1 / 2) * ∑ H, unif (W × J → Λ) H * ∑ w, b rk w (H (w, j H rk)) := by
        simp only [mul_sum (s := (univ : Finset Y)), mul_sum (s := (univ : Finset (W × J → Λ)))]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ rk, (1 / 2) * (∑ x : Λ × V, |l (rk, x) - l' (rk, x)| + κ rk * devR J χ) :=
        sum_le_sum fun rk _ => mul_le_mul_of_nonneg_left (dv rk) (by positivity)
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, tv, Fintype.sum_prod_type (α₁ := Y), mul_add]

theorem OK.law0 (h : S.OK P cmt wOf n0) (v) : 0 ≤ S.law P v := sum_nonneg fun x _ => by
  split_ifs
  · exact mul_nonneg (h.ρ0 _) (mul_nonneg (unif_isLaw.nonneg _)
      (div_nonneg (mul_nonneg (h.P0 _) (h.κ0 _ _ _ _)) (h.pos.le.trans (h.n _))))
  · exact le_rfl

theorem OK.dom (h : S.OK P cmt wOf n0) (rk : Y) (x : Λ) (w : W) :
    Fintype.card Λ * ∑ v, S.law P (rk, x, v) * ind (wOf rk v) w
      ≤ (∑ r, S.ρ r * ind (S.rk r) rk) / n0 * ∑ y, P y * ind (cmt rk y) w := by
  have hN : (0 : ℝ) < Fintype.card Λ := by positivity
  have e := S.sum_law P (fun v => ind v.1 rk * (ind v.2.1 x * ind (wOf v.1 v.2.2) w))
  rw [Fintype.sum_prod_type, sum_eq_single rk (fun b _ hb => by simp [ind, hb]) (by simp),
    Fintype.sum_prod_type, sum_eq_single x (fun b _ hb => by simp [ind, hb]) (by simp)] at e
  have i1 : ind rk rk = 1 := by simp [ind]
  have i2 : ind x x = 1 := by simp [ind]
  simp only [i1, i2, one_mul, h.commit] at e
  rw [e, mul_sum, sum_div, sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (h.ρ0 r)
  by_cases hr : S.rk r = rk
  swap
  · simp [ind, hr]
  rw [hr, i1, Fintype.sum_prod_type, mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm, sum_eq_single x (fun b _ hb => by simp [ind, hb]) (by simp)]
  simp only [i2, one_mul, ← sum_mul, ← mul_sum, ← sum_div, unif]
  have a : P y * (∑ a, S.κ r y x a) / S.n r ≤ P y / n0 :=
    div_le_div₀ (h.P0 y) (mul_le_of_le_one_right (h.P0 y) (h.κ1 r y x)) h.pos (h.n r)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right a (ind_nonneg (cmt rk y) w)).trans
    (le_of_eq (by ring)))
  field_simp

/-- two signers, adaptive slice: the oracle costs (1/n0 + 1/n0') sqrt(2 ln(2 N_J) Col(mu));
no factor |Ch|, |list space| or sqrt N_J -/
theorem pair {S' : Sgn Ω Y N Λ A V} {n0' : ℝ} (h : S.OK P cmt wOf n0) (h' : S'.OK P cmt wOf n0')
    (hχ : ∀ rk, colp (cmt rk) P ≤ χ) (j : (W × J → Λ) → Y → J)
    (φ : Y → V → (W × J → Λ) → ℝ) (hφ : ∀ a b c, |φ a b c| ≤ 1 / 2) :
    |S.real P cmt j φ - S'.real P cmt j φ| ≤ tv (S.law P) (S'.law P) + (1 / 2) * S.off P + (1 / 2) * S'.off P
      + (1 / n0 + 1 / n0') * devR J χ := by
  have a := realA_mid_close h hχ j φ hφ
  have a' := realA_mid_close h' hχ j φ hφ
  have k0 : ∀ {S : Sgn Ω Y N Λ A V} {n0 : ℝ}, S.OK P cmt wOf n0 → ∀ rk,
      0 ≤ (∑ r, S.ρ r * ind (S.rk r) rk) / n0 := fun h rk =>
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg (h.ρ0 _) (ind_nonneg _ _)) h.pos.le
  have k1 : ∀ {S : Sgn Ω Y N Λ A V} {n0 : ℝ}, S.OK P cmt wOf n0 →
      ∑ rk, (∑ r, S.ρ r * ind (S.rk r) rk) / n0 ≤ 1 / n0 := fun h => by
    rw [← sum_div, sum_comm]
    exact div_le_div_of_nonneg_right (by simpa [ind] using h.ρ1) h.pos.le
  have m := mid_weight_close (wOf := wOf) (S.law P) (S'.law P) _ (fun rk => add_nonneg (k0 h rk) (k0 h' rk)) hχ
    (fun rk x w => by
      rw [add_mul]
      refine le_trans ?_ (add_le_add (h.dom rk x w) (h'.dom rk x w))
      rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by positivity)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (ind_nonneg _ _)
      rw [abs_le]; constructor <;> linarith [h.law0 (rk, x, v), h'.law0 (rk, x, v)]) j φ hφ
  rw [sum_add_distrib] at m
  have k := mul_le_mul_of_nonneg_right (add_le_add (k1 h) (k1 h')) (show 0 ≤ devR J χ from Real.sqrt_nonneg _)
  rw [abs_sub_comm] at a'
  have := abs_sub_le (S.real P cmt j φ) (mid wOf (S.law P) j φ) (S'.real P cmt j φ)
  have := abs_sub_le (mid wOf (S.law P) j φ) (mid wOf (S'.law P) j φ) (S'.real P cmt j φ)
  have e : (1 / n0 + 1 / n0') * devR J χ = devR J χ / n0 + devR J χ / n0' := by ring
  linarith
end Sgn
end ListRejectionSig.ListSignerMasking
#print axioms ListRejectionSig.ListSignerMasking.dev_hoeff
#print axioms ListRejectionSig.ListSignerMasking.Sgn.realA_mid_close
#print axioms ListRejectionSig.ListSignerMasking.Sgn.pair
