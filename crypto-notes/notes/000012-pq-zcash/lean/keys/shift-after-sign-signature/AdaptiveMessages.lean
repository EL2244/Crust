import OneSpendComposed

/-! Two signers compared when the message (and rho) may depend on the whole oracle H. The proof compares
two real signers (key vs key, key vs the zero key of an output), at a factor (1+|C|) sqrt|J| on eps_RO. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking

variable {R M Y W J C K : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M]
  [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype K]

theorem ind_nonneg {A : Type*} [DecidableEq A] (a b : A) : 0 ≤ ind a b := by
  unfold ind; split_ifs <;> norm_num
theorem ind_le {A : Type*} [DecidableEq A] (a b : A) : ind a b ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- deviation of pH on an adaptively chosen slice -/
theorem dev_adapt {N : Type*} [Fintype N] (a : N → W) (D : N → ℝ) (acc : N → C → ℝ)
    (hD : ∀ y, 0 ≤ D y) (h0 : ∀ y c, 0 ≤ acc y c) (h1 : ∀ y c, acc y c ≤ 1) (j : (W × J → C) → J) :
    ∑ H, unif (W × J → C) H * |pH (fun y => (a y, j H)) D acc H - pbar D acc|
      ≤ Real.sqrt (Fintype.card J * colp a D) := by
  have hH : IsLaw (unif (W × J → C)) := unif_isLaw
  refine (jensen _ _ hH).trans (Real.sqrt_le_sqrt ?_)
  calc _ ≤ ∑ H, unif (W × J → C) H * ∑ i : J, (pH (fun y => (a y, i)) D acc H - pbar D acc) ^ 2 :=
        sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun i : J => (pH (fun y => (a y, i)) D acc H - pbar D acc) ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ (j H))) (hH.nonneg H)
    _ = ∑ i : J, ∑ H, unif (W × J → C) H * (pH (fun y => (a y, i)) D acc H - pbar D acc) ^ 2 := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ i : J, colp a D := sum_le_sum fun i _ =>
        (var_pH _ D acc hD h0 h1).trans (le_of_eq (by simp [colp, ind]))
    _ = _ := by simp

theorem colp_dom {N N' : Type*} [Fintype N] [Fintype N'] (a : N → W) (D : N → ℝ) (a' : N' → W)
    (D' : N' → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (hD : ∀ y, 0 ≤ D y) (hD' : ∀ y, 0 ≤ D' y)
    (h : ∀ G : W → ℝ, (∀ w, 0 ≤ G w) → ∑ v, D' v * G (a' v) ≤ κ * ∑ y, D y * G (a y)) :
    colp a' D' ≤ κ ^ 2 * colp a D := by
  simp only [colp, mul_assoc, ← mul_sum]
  refine (h (fun w => ∑ v, D' v * ind w (a' v)) fun w =>
    sum_nonneg fun v _ => mul_nonneg (hD' _) (ind_nonneg _ _)).trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h (fun w => ind (a y) w) fun _ => ind_nonneg _ _) (hD y)

namespace Setup
variable (S : Setup R M Y W J C)

/-- real run; the slice (rho, m) = j H rk is any function of the whole oracle and of rk -/
noncomputable def realA (f : M →ₗ[R] Y) (s : M) (j : (W × J → C) → Y → J)
    (φ : Y → C → M → (W × J → C) → ℝ) : ℝ :=
  ∑ r, S.rand f (f s) r * ∑ H, unif (W × J → C) H * ∑ y,
    S.D y * S.acc s y (H (S.hi (f y), j H (f s + f r)))
      / pH (fun y => (S.hi (f y), j H (f s + f r))) S.D (S.acc s) H *
    φ (f s + f r) (H (S.hi (f y), j H (f s + f r)))
      (y + S.ι (H (S.hi (f y), j H (f s + f r))) • s + S.ι (H (S.hi (f y), j H (f s + f r))) • r) H

/-- law of (rk, c, Z) after one accepted trial -/
noncomputable def law1 (f : M →ₗ[R] Y) (s : M) (v : Y × (C × M)) : ℝ :=
  ∑ r, S.rand f (f s) r * (ind (f s + f r) v.1 *
    accepted (S.src s) S.tgt S.Mr (v.2.1, v.2.2 - S.ι v.2.1 • r))

variable {S} {s : M}

theorem sum_law1 (f : M →ₗ[R] Y) (Ψ : Y × (C × M) → ℝ) :
    ∑ v, S.law1 f s v * Ψ v = ∑ r, S.rand f (f s) r * ∑ v, accepted (S.src s) S.tgt S.Mr v *
      Ψ (f s + f r, (v.1, v.2 + S.ι v.1 • r)) := by
  simp only [law1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, sum_eq_single (f s + f r)]
  · simp only [ind, ite_true, one_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [shift_sum _ (S.ι c • r)]; simp
  · intro b _ hb; simp [ind, hb.symm]
  · simp

theorem sum_law1' (f : M →ₗ[R] Y) (Ψ : Y × (C × M) → ℝ) :
    ∑ v, S.law1 f s v * Ψ v = ∑ r, S.rand f (f s) r * ∑ y, ∑ c,
      unif C c * (S.D y * S.acc s y c) / pbar S.D (S.acc s) *
      Ψ (f s + f r, (c, y + S.ι c • s + S.ι c • r)) := by
  rw [sum_law1]
  refine sum_congr rfl fun r _ => congrArg _ ?_
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [shift_sum _ (S.ι c • s)]
  simp only [accepted, trial_eq, pacc_pbar]

theorem commit (f : M →ₗ[R] Y) (y r : M) (c : R) : f (y + c • s + c • r) - c • (f s + f r) = f y := by
  simp only [map_add, map_smul, smul_add]; abel

theorem OK.law0 (h : S.OK s) (f : M →ₗ[R] Y) (v) : 0 ≤ S.law1 f s v :=
  sum_nonneg fun _ _ => mul_nonneg (h.rand0 _ _ _) (mul_nonneg (ind_nonneg _ _)
    ((accepted_isLaw h.src0 h.tgt h.M h.δ).nonneg _))

/-- w1 as a function of (rk, c, Z) -/
def wOf (S : Setup R M Y W J C) (f : M →ₗ[R] Y) (v : Y × (C × M)) : W := S.hi (f v.2.2 - S.ι v.2.1 • v.1)

noncomputable def mass (S : Setup R M Y W J C) (f : M →ₗ[R] Y) (s : M) (rk : Y) : ℝ :=
  (∑ r, S.rand f (f s) r * ind (f s + f r) rk) * (S.Mr / (1 - S.δ s))

theorem OK.mass0 (h : S.OK s) (f : M →ₗ[R] Y) (rk : Y) : 0 ≤ S.mass f s rk :=
  mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (h.rand0 _ _ _) (ind_nonneg _ _))
    (div_nonneg h.M.le (by linarith [h.δ]))

theorem OK.mass1 (h : S.OK s) (f : M →ₗ[R] Y) : ∑ rk, S.mass f s rk ≤ S.Mr / (1 - S.δ s) := by
  simp only [mass, ← sum_mul]
  refine mul_le_of_le_one_left (div_nonneg h.M.le (by linarith [h.δ])) ?_
  rw [sum_comm]
  simpa [ind] using rand1 (S := S) f (f s)

theorem OK.dom (h : S.OK s) (f : M →ₗ[R] Y) (rk : Y) (G : W → ℝ) (hG : ∀ w, 0 ≤ G w) :
    ∑ v : C × M, S.law1 f s (rk, v) * G (S.wOf f (rk, v)) ≤ S.mass f s rk * ∑ y, S.D y * G (S.hi (f y)) := by
  have hC : IsLaw (unif C) := unif_isLaw
  have hk : 0 ≤ S.Mr / (1 - S.δ s) := div_nonneg h.M.le (by linarith [h.δ])
  have e := sum_law1' (S := S) (s := s) f (fun v => ind v.1 rk * G (S.wOf f v))
  rw [Fintype.sum_prod_type, sum_eq_single rk (fun b _ hb => by simp [ind, hb]) (by simp)] at e
  have i1 : ind rk rk = 1 := by simp [ind]
  simp only [i1, one_mul] at e
  rw [e, mass, sum_mul, sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (h.rand0 _ _ _)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [wOf, commit, h.pbar]
  calc _ ≤ ∑ c, unif C c * (ind (f s + f r) rk * (S.Mr / (1 - S.δ s) * (S.D y * G (S.hi (f y))))) := by
        refine sum_le_sum fun c _ => ?_
        have : 0 ≤ unif C c * (ind (f s + f r) rk * (S.Mr / (1 - S.δ s) * (S.D y * G (S.hi (f y))))) :=
          mul_nonneg (hC.nonneg _) (mul_nonneg (ind_nonneg _ _)
            (mul_nonneg hk (mul_nonneg (h.D.nonneg _) (hG _))))
        refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right this (min_le_left 1 _ : S.acc s y c ≤ 1))
        rw [div_div_eq_mul_div]; unfold acc; ring
    _ = _ := by rw [← sum_mul, hC.sum, one_mul]

/-- the un-normalised middle functional -/
noncomputable def mid (S : Setup R M Y W J C) (f : M →ₗ[R] Y) (l : Y × (C × M) → ℝ)
    (j : (W × J → C) → Y → J) (φ : Y → C → M → (W × J → C) → ℝ) : ℝ :=
  ∑ H, unif (W × J → C) H * ∑ v, l v *
    (Fintype.card C * ind (H (S.wOf f v, j H v.1)) v.2.1 * φ v.1 v.2.1 v.2.2 H)

theorem realA_mid_close (h : S.OK s) (f : M →ₗ[R] Y) (j : (W × J → C) → Y → J) (φ : Y → C → M → (W × J → C) → ℝ)
    (hφ : ∀ a b c d, |φ a b c d| ≤ 1 / 2) :
    |S.realA f s j φ - S.mid f (S.law1 f s) j φ| ≤ (1 / 2) * (S.Mr / (1 - S.δ s)) *
      Real.sqrt (Fintype.card J * colp (fun y => S.hi (f y)) S.D) := by
  have hH : IsLaw (unif (W × J → C)) := unif_isLaw
  have hd : 0 < 1 - S.δ s := by linarith [h.δ]
  have hM := h.M
  have hp : 0 < pbar S.D (S.acc s) := by rw [h.pbar]; positivity
  have hN : (Fintype.card C : ℝ) ≠ 0 := by positivity
  have e : S.mid f (S.law1 f s) j φ = ∑ r, S.rand f (f s) r * ∑ H, unif (W × J → C) H * ∑ y,
      S.D y * S.acc s y (H (S.hi (f y), j H (f s + f r))) / pbar S.D (S.acc s) *
      φ (f s + f r) (H (S.hi (f y), j H (f s + f r)))
      (y + S.ι (H (S.hi (f y), j H (f s + f r))) • s + S.ι (H (S.hi (f y), j H (f s + f r))) • r) H := by
    simp only [mid, sum_law1']
    simp only [mul_sum (s := (univ : Finset M)) , mul_sum (s := (univ : Finset (W × J → C)))]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun H _ => sum_congr rfl fun y _ => ?_
    rw [mul_left_comm]
    congr 2
    simp only [wOf, commit]
    rw [sum_eq_single (H (S.hi (f y), j H (f s + f r))) (fun b _ hb => by simp [ind, hb.symm]) (by simp)]
    simp only [ind, ite_true, unif]; field_simp
  rw [e]
  refine avg_abs_le _ _ _ _ (h.rand0 _ _) (rand1 _ _) (by positivity) fun r => ?_
  have dv := dev_adapt (fun y => S.hi (f y)) S.D (S.acc s) h.D.nonneg h.acc0 (fun _ _ => min_le_left _ _)
    (fun H => j H (f s + f r))
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ H, unif (W × J → C) H * ((1 / 2) * (|pH (fun y => (S.hi (f y), j H (f s + f r))) S.D (S.acc s) H
          - pbar S.D (S.acc s)| / pbar S.D (S.acc s))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hH.nonneg H)]
        refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg H)
        exact (test_le_tv _ _ _ fun y => hφ _ _ _ _).trans
          (tv_rescale (fun y => S.D y * S.acc s y (H (S.hi (f y), j H (f s + f r)))) _
            (fun y => mul_nonneg (h.D.nonneg _) (h.acc0 _ _)) hp)
    _ = (1 / 2) * (S.Mr / (1 - S.δ s)) * ∑ H, unif (W × J → C) H *
          |pH (fun y => (S.hi (f y), j H (f s + f r))) S.D (S.acc s) H - pbar S.D (S.acc s)| := by
        rw [mul_sum]; refine sum_congr rfl fun H _ => ?_
        generalize |pH (fun y => (S.hi (f y), j H (f s + f r))) S.D (S.acc s) H - pbar S.D (S.acc s)| = t
        rw [h.pbar, div_div_eq_mul_div]; ring
    _ ≤ _ := by gcongr

theorem mid_weight_close (f : M →ₗ[R] Y) (l l' : Y × (C × M) → ℝ) (κ : Y → ℝ) (hκ : ∀ rk, 0 ≤ κ rk)
    (hD : ∀ y, 0 ≤ S.D y)
    (hdom : ∀ rk (G : W → ℝ), (∀ w, 0 ≤ G w) → ∑ v : C × M, |l (rk, v) - l' (rk, v)| * G (S.wOf f (rk, v))
      ≤ κ rk * ∑ y, S.D y * G (S.hi (f y)))
    (j : (W × J → C) → Y → J) (φ : Y → C → M → (W × J → C) → ℝ) (hφ : ∀ a b c d, |φ a b c d| ≤ 1 / 2) :
    |S.mid f l j φ - S.mid f l' j φ| ≤ tv l l' + (1 / 2) * Fintype.card C * (∑ rk, κ rk) *
      Real.sqrt (Fintype.card J * colp (fun y => S.hi (f y)) S.D) := by
  have hH : IsLaw (unif (W × J → C)) := unif_isLaw
  have hN : (0 : ℝ) < Fintype.card C := by positivity
  set q := Real.sqrt (Fintype.card J * colp (fun y => S.hi (f y)) S.D) with hq
  set A : C × M → C → ℝ := fun v c => ind c v.1 with hA
  set D' : Y → C × M → ℝ := fun rk v => |l (rk, v) - l' (rk, v)| with hD'
  have dv : ∀ rk, ∑ H, unif (W × J → C) H * pH (fun v => (S.wOf f (rk, v), j H rk)) (D' rk) A H
      ≤ (∑ v, D' rk v) / Fintype.card C + κ rk * q := fun rk => by
    have d1 := dev_adapt (fun v => S.wOf f (rk, v)) (D' rk) A (fun _ => abs_nonneg _)
      (fun _ _ => ind_nonneg _ _) (fun _ _ => ind_le _ _) (fun H => j H rk)
    have d2 := colp_dom (fun y => S.hi (f y)) S.D (fun v => S.wOf f (rk, v)) (D' rk) (κ rk) (hκ rk) hD
      (fun _ => abs_nonneg _) (hdom rk)
    have d3 : Real.sqrt (Fintype.card J * colp (fun v => S.wOf f (rk, v)) (D' rk)) ≤ κ rk * q := by
      rw [hq, ← Real.sqrt_sq (hκ rk), ← Real.sqrt_mul (sq_nonneg _), mul_left_comm]
      gcongr
    have d4 : pbar (D' rk) A = (∑ v, D' rk v) / Fintype.card C := by
      simp [pbar, hA, ind, unif, div_eq_mul_inv, sum_mul]
    have d5 : ∑ H, unif (W × J → C) H * (pH (fun v => (S.wOf f (rk, v), j H rk)) (D' rk) A H - pbar (D' rk) A)
        ≤ _ := (sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hH.nonneg H)).trans d1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hH.sum] at d5
    linarith
  unfold mid
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ H, unif (W × J → C) H * ∑ rk, (1 / 2) * Fintype.card C *
          pH (fun v => (S.wOf f (rk, v), j H rk)) (D' rk) A H := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun H _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hH.nonneg H)]
        refine mul_le_mul_of_nonneg_left ?_ (hH.nonneg H)
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun rk _ => ?_
        rw [pH, mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hN, abs_of_nonneg (ind_nonneg _ _)]
        have := mul_le_mul_of_nonneg_left (hφ rk v.1 v.2 H) (mul_nonneg (abs_nonneg (l (rk, v) - l' (rk, v)))
          (mul_nonneg hN.le (ind_nonneg (H (S.wOf f (rk, v), j H rk)) v.1)))
        simp only [hA, hD']
        linarith
    _ = ∑ rk, (1 / 2) * Fintype.card C * ∑ H, unif (W × J → C) H *
          pH (fun v => (S.wOf f (rk, v), j H rk)) (D' rk) A H := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ rk, (1 / 2) * Fintype.card C * ((∑ v, D' rk v) / Fintype.card C + κ rk * q) :=
        sum_le_sum fun rk _ => mul_le_mul_of_nonneg_left (dv rk) (by positivity)
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← sum_div, ← sum_mul, tv, Fintype.sum_prod_type]
        simp only [hD']
        field_simp

theorem adapt_fixed {s' : M} (M' : ℝ) (h : S.OK s) (h' : ({S with Mr := M'} : Setup R M Y W J C).OK s')
    (f : M →ₗ[R] Y) (j : (W × J → C) → Y → J)
    (φ : Y → C → M → (W × J → C) → ℝ) (hφ : ∀ a b c d, |φ a b c d| ≤ 1 / 2) :
    |S.realA f s j φ - ({S with Mr := M'} : Setup R M Y W J C).realA f s' j φ|
      ≤ S.δ s + ({S with Mr := M'} : Setup R M Y W J C).δ s' + S.tvU f s + S.tvU f s'
      + (1 / 2) * (1 + Fintype.card C)
        * (S.Mr / (1 - S.δ s) + M' / (1 - ({S with Mr := M'} : Setup R M Y W J C).δ s'))
        * Real.sqrt (Fintype.card J * colp (fun y => S.hi (f y)) S.D) := by
  set S' : Setup R M Y W J C := {S with Mr := M'} with hS'
  have a := realA_mid_close h f j φ hφ
  have a' : |S'.realA f s' j φ - S.mid f (S'.law1 f s') j φ| ≤ (1 / 2) * (M' / (1 - S'.δ s')) *
      Real.sqrt (Fintype.card J * colp (fun y => S.hi (f y)) S.D) := realA_mid_close h' f j φ hφ
  have m := mid_weight_close (S := S) f (S.law1 f s) (S'.law1 f s') (fun rk => S.mass f s rk + S'.mass f s' rk)
    (fun rk => add_nonneg (h.mass0 f rk) (h'.mass0 f rk)) h.D.nonneg (fun rk G hG => by
      rw [add_mul]
      refine le_trans ?_ (add_le_add (h.dom f rk G hG) (h'.dom f rk G hG))
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      have : |S.law1 f s (rk, v) - S'.law1 f s' (rk, v)| ≤ S.law1 f s (rk, v) + S'.law1 f s' (rk, v) := by
        rw [abs_le]; constructor <;> linarith [h.law0 f (rk, v), h'.law0 f (rk, v)]
      exact (mul_le_mul_of_nonneg_right this (hG _)).trans (le_of_eq (add_mul _ _ _))) j φ hφ
  have t : tv (S.law1 f s) (S'.law1 f s') ≤ (S.δ s + S.tvU f s) + (S'.δ s' + S.tvU f s') :=
    tv_le_of_tests _ _ _ fun Ψ hΨ => by
      rw [sum_law1, sum_law1]
      have b' := hop_to_keyfree h' f Ψ hΨ
      rw [abs_sub_comm] at b'
      exact (abs_sub_le _ _ _).trans (add_le_add (hop_to_keyfree h f Ψ hΨ) b')
  have k : ∑ rk, (S.mass f s rk + S'.mass f s' rk) ≤ S.Mr / (1 - S.δ s) + M' / (1 - S'.δ s') := by
    rw [sum_add_distrib]; exact add_le_add (h.mass1 f) (h'.mass1 f)
  have k' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
    (show (0 : ℝ) ≤ (1 / 2) * Fintype.card C by positivity))
    (Real.sqrt_nonneg (Fintype.card J * colp (fun y => S.hi (f y)) S.D))
  rw [abs_sub_comm] at a'
  have := abs_sub_le (S.realA f s j φ) (S.mid f (S.law1 f s) j φ) (S'.realA f s' j φ)
  have := abs_sub_le (S.mid f (S.law1 f s) j φ) (S.mid f (S'.law1 f s') j φ) (S'.realA f s' j φ)
  linarith

end Setup
end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.Setup.adapt_fixed
