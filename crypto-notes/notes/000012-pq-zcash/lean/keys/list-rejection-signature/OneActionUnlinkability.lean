import Unlinkability
import LeftoverHashProduct

/-! Unlinkability, one action, composed with the leftover-hash lemma; the grid-mass term eta is bounded. -/
set_option linter.unusedSectionVars false
open Finset Function Matrix
namespace ListRejectionSig.ListSignerMasking
namespace LS
section Prelim
variable {R M Y W J C Ω Λ K Z1 Z2 : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M] [DecidableEq M]
  [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Ω]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype K] [Fintype Z1] [Fintype Z2] {L : ℕ}
  {S : LS R M Y C Ω Λ L}

/-- orbit lists meet the marginal hypothesis of OK, for any index map -/
theorem marg_orbit {G J0 : Type*} [Group G] [MulAction G C] [Fintype J0] [DecidableEq J0]
    (S : LS R M Y C Ω (J0 → C) L) (idx : Fin L → J0 × G)
    (h : ∀ l a, S.chal l a = (idx a).2 • l (idx a).1) (a : Fin L) (F : C → ℝ) :
    ∑ l, unif (J0 → C) l * F (S.chal l a) = ∑ c, unif C c * F c := by
  simp only [h]; exact orbit_marg _ _ F

/-- the scheme's ratio: with P(y) = D(y) g(f y - e') / nu(y), ratio_a = nu D(y + c s) / D(y) on the grid -/
theorem ratio_grid (f : M →ₗ[R] Y) (e' : Y) (P : M → ℝ) (K : Key M Λ L) (y : M) (ν : ℝ)
    (hP : P y = S.D y * S.g (f y - e') / ν) (hg : S.g (f y - e') ≠ 0) (l a) :
    (S.trial f e' P K).ratio l y a = ν * S.D (y + S.ι (S.chal l a) • K.s) / S.D y := by
  simp only [Trial.ratio, trial, tgt, hP, map_add, map_smul, add_sub_cancel_right]
  rw [div_div_eq_mul_div, mul_right_comm, mul_div_mul_right _ _ hg, mul_comm]

/-- the programming simulator (knows t and r, not s), slice fixed by rk -/
theorem sim_fixed (h : S.OK) (f : M →ₗ[R] Y) (T : Finset Y) (e' : Y) (P : M → ℝ) (K : Key M Λ L)
    (ht : (S.trial f e' P K).OK) (mu : Y → Y → W) (χ : ℝ) (hχ : ∀ rk, colp (fun y => mu rk (f y - e')) P ≤ χ)
    (j : Y → J) (φ : Y → Fin L × C × M → (W × J → Λ) → ℝ) (hφ : ∀ a b c, |φ a b c| ≤ 1 / 2) :
    |S.real f T e' P K mu (fun _ => j) φ - S.idl f T e' (f K.s) fun v => ∑ H, unif (W × J → Λ) H *
        φ v.1 v.2.2 (update H (mu v.1 (f v.2.2.2.2 - S.ι v.2.2.2.1 • v.1 - e'), j v.1) v.2.1)|
      ≤ (S.d f e' P K + S.η f T e' (f K.s) / 2 + K.M' / L * devR J χ / 2) / S.pmin := by
  have hH : IsLaw (unif (W × J → Λ)) := unif_isLaw
  have hN : (Fintype.card Λ : ℝ) ≠ 0 := by positivity
  have a := Sgn.realA_mid_close (h.sgn (T := T) ht mu) hχ (fun _ => j) φ hφ
  have b := h.law_idl (T := T) ht (fun v => ∑ H, unif (W × J → Λ) H *
        φ v.1 v.2.2 (update H (mu v.1 (f v.2.2.2.2 - S.ι v.2.2.2.1 • v.1 - e'), j v.1) v.2.1)) fun v => by
    simpa using avg_abs_le (unif (W × J → Λ)) _ (fun _ => 0) (1 / 2) hH.nonneg hH.sum.le
      (by norm_num) (fun H => by rw [sub_zero]; exact hφ _ _ _)
  have o := h.off (T := T) ht
  refine le_trans ((abs_sub_le _ _ _).trans (add_le_add a (le_trans (le_of_eq ?_) b))) ?_
  · congr 2
    simp only [Sgn.mid, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [resample (mu v.1 (f v.2.2.2.2 - S.ι v.2.2.2.1 • v.1 - e'), j v.1)]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_eq_single v.2.1 (fun x _ hx => by simp [ind, hx]) (by simp)]
    simp only [update_self, ind, ite_true, unif]; field_simp
  · have : (S.d f e' P K + S.η f T e' (f K.s) / 2 + K.M' / L * devR J χ / 2) / S.pmin
        = 1 / 2 * (devR J χ / (S.pmin / (K.M' / L))) + 1 / 2 * ((S.d f e' P K + S.η f T e' (f K.s)) / S.pmin)
          + 1 / 2 * (S.d f e' P K / S.pmin) := by rw [div_div_eq_mul_div (devR J χ)]; ring
    linarith

theorem pOk_eq (h : S.OK) (f : M →ₗ[R] Y) (e' t : Y) (r : Ω) :
    Trial.pOk (unif Λ) (S.tgt f e' t) (S.okr f e' t r) = ∑ c, unif C c * ∑ z, S.D z *
      (S.g (f z - S.ι c • t - e') * S.ok c (z + S.ι c • S.emb r) (f z - S.ι c • t - e')) := by
  have hL : (L : ℝ) ≠ 0 := by have := h.L0; positivity
  have : ∀ x : ℝ, ∑ a : Fin L, (1 / L) * x = x := fun x => by simp [hL]
  rw [← this (∑ c, _), Trial.pOk, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← h.marg a, sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [okr, Trial.ideal, tgt]; ring

theorem pB_eq (r : Ω) : S.pB r = ∑ c, unif C c * ∑ z, S.D z * S.gbar c (z + S.ι c • S.emb r) := by
  rw [pB, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [Setup.shift_sum _ (S.ι c • S.emb r), mul_sum]
  simp [mul_assoc]

theorem gbar1 (h : S.OK) (hg : ∑ w, unif Y w * S.g w ≤ 1) (c Z) : S.gbar c Z ≤ 1 :=
  (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.g0 _) (h.ok1 _ _ _))
    (unif_isLaw.nonneg _)).trans hg

theorem h_mean (h : S.OK) (hD : ∑ z, S.D z ≤ 1) (hg : ∑ w, unif Y w * S.g w ≤ 1) (f : M →ₗ[R] Y) (t : Y) (r : Ω) :
    ∑ e', unif Y e' * |Trial.pOk (unif Λ) (S.tgt f e' t) (S.okr f e' t r) - S.pB r| ≤ 2 := by
  have hC : IsLaw (unif C) := unif_isLaw
  have hY : IsLaw (unif Y) := unif_isLaw
  have b0 : 0 ≤ S.pB r := sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hC.nonneg _) (h.D0 _)) (h.gbar0 _ _)
  have b1 : S.pB r ≤ 1 := by
    rw [pB_eq, ← hC.sum]
    exact sum_le_sum fun c _ => mul_le_of_le_one_right (hC.nonneg _)
      ((sum_le_sum fun z _ => mul_le_of_le_one_right (h.D0 _) (gbar1 h hg _ _)).trans hD)
  have m : ∑ e', unif Y e' * Trial.pOk (unif Λ) (S.tgt f e' t) (S.okr f e' t r) = S.pB r := by
    simp only [pOk_eq h, pB_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [gbar, ← Equiv.sum_comp (Equiv.subLeft (f z - S.ι c • t)) (fun w => unif Y w * (S.g w * S.ok c _ w))]
    simp only [mul_sum, Equiv.subLeft_apply, unif]
    exact sum_congr rfl fun _ _ => by ring
  calc _ ≤ ∑ e', unif Y e' * (Trial.pOk (unif Λ) (S.tgt f e' t) (S.okr f e' t r) + S.pB r) :=
        sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (by
          have : 0 ≤ Trial.pOk (unif Λ) (S.tgt f e' t) (S.okr f e' t r) := by
            rw [pOk_eq h]
            exact sum_nonneg fun _ _ => mul_nonneg (hC.nonneg _) (sum_nonneg fun _ _ =>
              mul_nonneg (h.D0 _) (mul_nonneg (h.g0 _) (h.ok0 _ _ _)))
          rw [abs_le]; constructor <;> linarith) (hY.nonneg _)
    _ ≤ 2 := by simp only [mul_add, sum_add_distrib, m, ← sum_mul, hY.sum]; linarith

/-- second moment over y1, with the retry test inside -/
theorem h_var (h : S.OK) {μ : K → ℝ} (hμ : IsLaw μ) (f : K → M →ₗ[R] Y) (t : K → Y) (σ : Z1 × Z2 ≃ M)
    (D1 : Z1 → ℝ) (D2 : Z2 → ℝ) (h1 : ∀ z, 0 ≤ D1 z) (h2 : ∀ z, 0 ≤ D2 z) (hD : ∀ z, S.D (σ z) = D1 z.1 * D2 z.2)
    (hh : K → Z1 → Y) (ι2 : Z2 → Y) (hf : ∀ k z, f k (σ z) = hh k z.1 + ι2 z.2)
    (ν : ℝ) (hν : ∀ w, ∑ z, D2 z * S.g (w + ι2 z) ≤ ν) (bad : Z1 → Z1 → ℝ) (hb0 : ∀ x x', 0 ≤ bad x x')
    (hb : ∀ x x', 1 ≤ bad x x' ∨ ∀ u, ∑ k, μ k * ind (hh k x' - hh k x) u = 1 / Fintype.card Y) (r : Ω) :
    ∑ k, μ k * ∑ e', unif Y e' * |Trial.pOk (unif Λ) (S.tgt (f k) e' (t k)) (S.okr (f k) e' (t k) r) - S.pB r|
      ≤ ν * Real.sqrt (∑ x, ∑ x', D1 x * D1 x' * bad x x') := by
  have hC : IsLaw (unif C) := unif_isLaw
  have hY : IsLaw (unif Y) := unif_isLaw
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  have ν0 : 0 ≤ ν := (sum_nonneg fun _ _ => mul_nonneg (h2 _) (h.g0 _)).trans (hν 0)
  set B : C → Z1 → Y → ℝ := fun c x w =>
    ∑ z, D2 z * (S.g (w + ι2 z) * S.ok c (σ (x, z) + S.ι c • S.emb r) (w + ι2 z)) with hB
  have B0 : ∀ c x w, 0 ≤ B c x w := fun _ _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (h2 _) (mul_nonneg (h.g0 _) (h.ok0 _ _ _))
  have B1 : ∀ c x w, B c x w ≤ ν := fun _ _ w => (sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.g0 _) (h.ok1 _ _ _)) (h2 _)).trans (hν w)
  set ψ : C → Z1 → Y → ℝ := fun c x w => D1 x * (B c x w - ∑ w, unif Y w * B c x w) with hψ
  have e : ∀ k e', Trial.pOk (unif Λ) (S.tgt (f k) e' (t k)) (S.okr (f k) e' (t k) r) - S.pB r
      = ∑ c, unif C c * ∑ x, ψ c x (-(S.ι c • t k) + hh k x - e') := fun k e' => by
    rw [pOk_eq h, pB_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sub, ← sum_sub_distrib, ← Equiv.sum_comp σ, Fintype.sum_prod_type]
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    have : ∑ w, unif Y w * B c x w = ∑ z, D2 z * S.gbar c (σ (x, z) + S.ι c • S.emb r) := by
      simp only [hB, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [gbar, Setup.shift_sum (fun w => unif Y w * (S.g w * S.ok c _ w)) (ι2 z), mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [unif]; ring
    simp only [hψ, this]
    simp only [hB, ← sum_sub_distrib, mul_sum, hD, hf]
    refine sum_congr rfl fun z _ => ?_
    rw [show -(S.ι c • t k) + hh k x - e' + ι2 z = hh k x + ι2 z - S.ι c • t k - e' by abel]; ring
  have v : ∀ c, ∑ k, μ k * ∑ e', unif Y e' * |∑ x, ψ c x (-(S.ι c • t k) + hh k x - e')|
      ≤ ν * Real.sqrt (∑ x, ∑ x', D1 x * D1 x' * bad x x') := fun c => by
    have p := pair_var hμ (fun k => -(S.ι c • t k)) hh bad hb0 hb (ψ c) (fun x => by
      simp only [hψ, ← mul_sum, sum_sub_distrib, unif, sum_const, card_univ, nsmul_eq_mul]
      field_simp; ring) (fun x => D1 x * ν) fun x w => by
        rw [hψ, abs_mul, abs_of_nonneg (h1 x)]
        refine mul_le_mul_of_nonneg_left ?_ (h1 x)
        have l0 : 0 ≤ ∑ w, unif Y w * B c x w := sum_nonneg fun _ _ => mul_nonneg (hY.nonneg _) (B0 _ _ _)
        have u : ∑ w, unif Y w * B c x w ≤ ∑ w, unif Y w * ν :=
          sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (B1 _ _ _) (hY.nonneg _)
        rw [← sum_mul, hY.sum] at u
        rw [abs_le]; constructor <;> linarith [B0 c x w, B1 c x w]
    have jn := jensen _ (fun q : K × Y => ∑ x, ψ c x (-(S.ι c • t q.1) + hh q.1 x - q.2)) (hμ.prod hY)
    simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum] at jn
    refine jn.trans ((Real.sqrt_le_sqrt p).trans (le_of_eq ?_))
    rw [← Real.sqrt_sq ν0, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ν0]
    simp only [mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  calc _ ≤ ∑ k, μ k * ∑ e', unif Y e' * ∑ c, unif C c * |∑ x, ψ c x (-(S.ι c • t k) + hh k x - e')| :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (by
          rw [e]
          exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun c _ => by
            rw [abs_mul, abs_of_nonneg (hC.nonneg c)]))) (hY.nonneg _)) (hμ.nonneg _)
    _ = ∑ c, unif C c * ∑ k, μ k * ∑ e', unif Y e' * |∑ x, ψ c x (-(S.ι c • t k) + hh k x - e')| := by
        simp only [mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (v c) (hC.nonneg c)).trans
        (le_of_eq (by rw [← sum_mul, hC.sum, one_mul]))

theorem rand_avg (h : S.OK) (hρ : 0 < ∑ r, S.ρ r) (f : M →ₗ[R] Y) (T : Finset Y) (t : Y) (H : Ω → ℝ)
    (H0 : ∀ r, 0 ≤ H r) (H2 : ∀ r, H r ≤ 2) :
    ∑ r, S.rand f T t r * H r ≤ (∑ r, S.ρ r * (Fintype.card Y * unifOn T (t + f (S.emb r))) * H r
      + 2 * |mdev T (fun r => t + f (S.emb r)) S.joint|) / ∑ r, S.ρ r := by
  set a : Ω → ℝ := fun r => if t + f (S.emb r) ∈ T then S.ρ r else 0 with ha
  have a0 : ∀ r, 0 ≤ a r := fun r => by simp only [ha]; split_ifs; exacts [h.ρ0 r, le_rfl]
  have e1 : ∀ r, S.ρ r * (Fintype.card Y * unifOn T (t + f (S.emb r))) = Fintype.card Y / T.card * a r :=
    fun r => by simp only [ha, unifOn]; split_ifs <;> ring
  have e2 : mdev T (fun r => t + f (S.emb r)) S.joint = Fintype.card Y / T.card * ∑ r, a r - ∑ r, S.ρ r := by
    rw [mdev, Fintype.sum_prod_type]
    simp only [← sum_mul, h.joint_r, mul_sub, e1, mul_one, sum_sub_distrib, mul_sum]
  have e3 : ∀ r, a r = (∑ r, a r) * S.rand f T t r := fun r => by
    change _ = _ * (a r / ∑ r, a r)
    by_cases z : ∑ r, a r = 0
    · rw [z, zero_mul]; exact (sum_eq_zero_iff_of_nonneg fun x _ => a0 x).mp z r (mem_univ _)
    · field_simp
  have e4 : ∑ r, S.ρ r * (Fintype.card Y * unifOn T (t + f (S.emb r))) * H r
      = (Fintype.card Y / T.card * ∑ r, a r) * ∑ r, S.rand f T t r * H r := by
    rw [mul_sum _ _ (_ * _)]
    exact sum_congr rfl fun r _ => by rw [e1, e3 r]; ring
  have x0 : 0 ≤ ∑ r, S.rand f T t r * H r := sum_nonneg fun r _ => mul_nonneg (h.rand0 _ _) (H0 r)
  have x2 : ∑ r, S.rand f T t r * H r ≤ 2 :=
    (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (H2 r) (h.rand0 _ _)).trans
      (by rw [← sum_mul]; linarith [rand1 (S := S) (f := f) (T := T) t])
  rw [le_div_iff₀ hρ, e4, e2]
  generalize (Fintype.card Y / T.card * ∑ r, a r : ℝ) = α
  have := mul_le_mul (neg_le_abs (α - ∑ r, S.ρ r)) x2 x0 (abs_nonneg _)
  linarith

theorem η_avg (h : S.OK) (hρ : 0 < ∑ r, S.ρ r) (hD : ∑ z, S.D z ≤ 1) (hg : ∑ w, unif Y w * S.g w ≤ 1)
    {μ : K → ℝ} (hμ : IsLaw μ) (f : K → M →ₗ[R] Y) (t : K → Y) {T : Finset Y} (hT : T.Nonempty) {E V : ℝ}
    (hE : ∀ r, ∑ k, μ k * ∑ e', unif Y e' *
      |Trial.pOk (unif Λ) (S.tgt (f k) e' (t k)) (S.okr (f k) e' (t k) r) - S.pB r| ≤ E)
    (hV : ∑ k, μ k * ∑ b, unif Y b * mdev (shiftT b T) (fun r => t k + f k (S.emb r)) S.joint ^ 2 ≤ V) :
    ∑ k, μ k * ∑ b, unif Y b * ∑ e', unif Y e' * S.η (f k) (shiftT b T) e' (t k)
      ≤ E + 2 * Real.sqrt V / ∑ r, S.ρ r := by
  have hY : IsLaw (unif Y) := unif_isLaw
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  set H : K → Ω → ℝ := fun k r => ∑ e', unif Y e' *
      |Trial.pOk (unif Λ) (S.tgt (f k) e' (t k)) (S.okr (f k) e' (t k) r) - S.pB r| with hH
  have e : ∀ k b, ∑ e', unif Y e' * S.η (f k) (shiftT b T) e' (t k)
      = ∑ r, S.rand (f k) (shiftT b T) (t k) r * H k r := fun k b => by
    simp only [η, hH, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have jn := jensen _ (fun q : K × Y => mdev (shiftT q.2 T) (fun r => t q.1 + f q.1 (S.emb r)) S.joint) (hμ.prod hY)
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum] at jn
  have jn := jn.trans (Real.sqrt_le_sqrt hV)
  have one : ∀ u, ∑ b, unif Y b * (Fintype.card Y * unifOn (shiftT b T) u) = 1 := fun u => by
    simp only [unif, ← mul_assoc, one_div_mul_cancel hN, one_mul, unifOn_shift]
    rw [← (unifOn_isLaw hT).sum]; exact Equiv.sum_comp (Equiv.subLeft u) (unifOn T)
  have m : ∑ k, μ k * ∑ b, unif Y b * ∑ r, S.ρ r *
      (Fintype.card Y * unifOn (shiftT b T) (t k + f k (S.emb r))) * H k r ≤ E * ∑ r, S.ρ r := by
    have : ∀ k, ∑ b, unif Y b * ∑ r, S.ρ r *
        (Fintype.card Y * unifOn (shiftT b T) (t k + f k (S.emb r))) * H k r = ∑ r, S.ρ r * H k r := fun k => by
      simp only [mul_sum (s := (univ : Finset Ω))]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_one (S.ρ r * H k r), ← one (t k + f k (S.emb r)), mul_sum _ _ (S.ρ r * H k r)]
      exact sum_congr rfl fun _ _ => by ring
    simp only [this]
    simp only [mul_sum (s := (univ : Finset Ω))]
    rw [sum_comm]
    refine sum_le_sum fun r _ => ?_
    simp only [mul_left_comm _ (S.ρ r), ← mul_sum]
    rw [mul_comm E]
    exact mul_le_mul_of_nonneg_left (hE r) (h.ρ0 r)
  simp only [e]
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (rand_avg h hρ (f k) _ (t k) (H k) (fun r => sum_nonneg fun _ _ => mul_nonneg (hY.nonneg _) (abs_nonneg _))
      (h_mean h hD hg (f k) (t k))) (hY.nonneg b)) (hμ.nonneg k)).trans ?_
  simp only [← mul_div_assoc, ← sum_div, mul_add, sum_add_distrib, mul_left_comm _ (2 : ℝ)]
  rw [div_le_iff₀ hρ, add_mul, div_mul_cancel₀ _ hρ.ne']
  refine add_le_add m ?_
  simp only [← mul_sum, mul_left_comm _ (2 : ℝ)]
  linarith
end Prelim

section Bounds
variable {F F' a c X1 X2 I Z1 Z2 R M W J C Λ : Type*} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] [Fintype X1] [Fintype X2]
  [Nonempty X2] [Fintype I] [Nonempty I] [Fintype Z1] [Fintype Z2]
  [CommRing R] [AddCommGroup M] [Module R M] [Fintype M] [DecidableEq M] [Module R ((c → F) × (c → F'))]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {L : ℕ}

local notation "Y" => (c → F) × (c → F')
local notation "K" => Matrix c a F × Matrix c a F'

theorem bad_two {X : Type*} (π : X → a → F) (π' : X → a → F') (x x' : X) :
    1 ≤ ind (π x) (π x') + ind (π' x) (π' x') ∨ ∀ u : Y, ∑ k : K, μ2 F F' a c k *
      ind ((k.1 *ᵥ π x', k.2 *ᵥ π' x') - (k.1 *ᵥ π x, k.2 *ᵥ π' x)) u = 1 / Fintype.card (Y) := by
  by_cases e : π x = π x'
  · left; have := ind_nonneg (π' x) (π' x'); rw [show ind (π x) (π x') = 1 by simp [ind, e]]; linarith
  by_cases e' : π' x = π' x'
  · left; have := ind_nonneg (π x) (π x'); rw [show ind (π' x) (π' x') = 1 by simp [ind, e']]; linarith
  refine Or.inr fun u => ?_
  have o1 := one_point (c := c) (π x' - π x) (sub_ne_zero.mpr (Ne.symm e)) 0 u.1
  have o2 := one_point (c := c) (π' x' - π' x) (sub_ne_zero.mpr (Ne.symm e')) 0 u.2
  rw [Fintype.card_prod, Nat.cast_mul, ← one_div_mul_one_div, ← o1, ← o2, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun A _ => sum_congr rfl fun A' _ => ?_
  simp only [μ2, ind, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, mulVec_sub, add_zero, ite_and]
  split_ifs <;> simp

/-- E over uniform (A, e, e') -/
noncomputable def meanKeyOffsets (F F' a c : Type*) [Fintype (Matrix c a F)] [Fintype (Matrix c a F')]
    [Fintype ((c → F) × (c → F'))]
    (G : Matrix c a F × Matrix c a F' → (c → F) × (c → F') → (c → F) × (c → F') → ℝ) : ℝ :=
  ∑ k, μ2 F F' a c k * ∑ e, unif _ e * ∑ e', unif _ e' * G k e e'

/-- **Unlinkability, one action, true randomness.** R_q = F x F'; A, e, e', H uniform; N' = |I| keys, the two compared
keys chosen from (A, e); slice (tag, m) any function of (A, e, e', H, rk); the distinguisher sees everything public,
the keys, (rk, a, c, Z) and all of H. -/
theorem unlink_one_action (S : LS R M Y C (X1 × X2) Λ L) (h : S.OK)
    -- Rand
    {π : X1 → a → F} {π' : X1 → a → F'} {ι : X2 → Y} {T : Finset Y} {n n1 c0 : ℝ} (G : Geo π π' ι T n n1 c0)
    (f : K → M →ₗ[R] Y) (hfr : ∀ k x, f k (S.emb x) = (k.1 *ᵥ π x.1, k.2 *ᵥ π' x.1) + ι x.2)
    (p1 : X1 → ℝ) (hρ : ∀ x, S.ρ x ≤ p1 x.1 / Fintype.card X2) (hρ1 : 0 < ∑ r, S.ρ r)
    -- nonce and grid
    (σ : Z1 × Z2 ≃ M) (D1 : Z1 → ℝ) (D2 : Z2 → ℝ) (h1 : IsLaw D1) (h2 : IsLaw D2)
    (hD : ∀ z, S.D (σ z) = D1 z.1 * D2 z.2) (ζ : Z1 → a → F) (ζ' : Z1 → a → F') (ι2 : Z2 → Y)
    (hf : ∀ k z, f k (σ z) = (k.1 *ᵥ ζ z.1, k.2 *ᵥ ζ' z.1) + ι2 z.2)
    (hg : ∑ w, unif Y w * S.g w ≤ 1) (ν : ℝ) (hν : ∀ w, ∑ z, D2 z * S.g (w + ι2 z) ≤ ν)
    -- order-o entropy bound X ≤ Xb
    (o Xb : ℝ) (o0 : 0 < o) (o1 : o ≤ 1) (m : C × M → ℝ) (m0 : ∀ y, 0 < m y) (m1 : ∑ y, m y ≤ 1) (X0 : 0 < Xb)
    (X1' : Xo o (fun v : (X1 × X2) × (C × M) => p1 v.1.1 / Fintype.card X2 *
      (unif C v.2.1 * S.D (v.2.2 - S.ι v.2.1 • S.emb v.1))) m ≤ Xb)
    -- signers
    (P : K → Y → M → ℝ) (hP : ∀ k e', IsLaw (P k e')) (s : I → K → M) (i i' : K → Y → I)
    (u u' : K → Y → Y → Λ → M → Fin L → ℝ) (M1 M2 : ℝ) (hu : ∀ k e e' l y b, 0 ≤ u k e e' l y b)
    (hu' : ∀ k e e' l y b, 0 ≤ u' k e e' l y b) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (mu : K → Y → Y → Y → Y → W) (χ : K → Y → Y → ℝ)
    (hχ : ∀ k e e' rk, colp (fun y => mu k e e' rk (f k y - e')) (P k e') ≤ χ k e e')
    (j : K → Y → Y → (W × J → Λ) → Y → J) (φ : K → Y → Y → Y → Fin L × C × M → (W × J → Λ) → ℝ)
    (hφ : ∀ k e e' x y z, |φ k e e' x y z| ≤ 1 / 2) :
    meanKeyOffsets F F' a c (fun k e e' =>
      |S.real (f k) (shiftT e T) e' (P k e') ⟨s (i k e) k, u k e e', M1⟩ (mu k e e') (j k e e') (φ k e e')
      - S.real (f k) (shiftT e T) e' (P k e') ⟨s (i' k e) k, u' k e e', M2⟩ (mu k e e') (j k e e') (φ k e e')|)
    ≤ meanKeyOffsets F F' a c (fun k e e' => (S.d (f k) e' (P k e') ⟨s (i k e) k, u k e e', M1⟩
          + S.d (f k) e' (P k e') ⟨s (i' k e) k, u' k e e', M2⟩ + (M1 / L + M2 / L) * devR J (χ k e e')) / S.pmin)
      + 2 * epsL o S.pmin Xb (Qtwo F F' c n) (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) (∑ r, S.ρ r) (Fintype.card I)
      + Fintype.card I * (ν * Real.sqrt (colp ζ D1 + colp ζ' D1)
          + 2 * Real.sqrt (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) / ∑ r, S.ρ r) / S.pmin := by
  have hμ : IsLaw (μ2 F F' a c) := μ2_isLaw
  have hY : IsLaw (unif Y) := unif_isLaw
  have hC : IsLaw (unif C) := unif_isLaw
  have p0 := h.p0
  have hj : ∀ x : X1 × X2, ∑ y, S.joint (x, y) ≤ p1 x.1 / Fintype.card X2 := fun x => (h.joint_r x).trans_le (hρ x)
  have j1 : 0 < ∑ z, S.joint z := h.sum_joint ▸ hρ1
  have D1' : ∑ z, S.D z ≤ 1 := by
    rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
    simp only [hD, ← mul_sum, h2.sum, mul_one, h1.sum, le_refl]
  have ord : Ord o S.pmin Xb _ S.joint m Set.univ := ⟨o0, o1, p0,
    fun z => mul_nonneg ((h.ρ0 _).trans (hρ z.1)) (mul_nonneg (hC.nonneg _) (h.D0 _)), m0, m1, h.joint0,
    fun z => by
      have q := mul_nonneg (hC.nonneg z.2.1) (h.D0 (z.2.2 - S.ι z.2.1 • S.emb z.1))
      rw [mul_div_assoc]
      exact mul_le_mul (hρ z.1) (div_le_div₀ q (mul_le_of_le_one_right q (gbar1 h hg _ _)) p0 (le_max_right _ _))
        (div_nonneg (mul_nonneg q (h.gbar0 _ _)) (p0.le.trans (le_max_right _ _))) ((h.ρ0 _).trans (hρ z.1)),
    fun z hz => absurd (Set.mem_univ _) hz, j1, X0, X1'⟩
  have l3 := leftover_hash_bound G ord hj (ω := fun _ : Unit => 1) ⟨fun _ => zero_le_one, by simp⟩ (fun x k _ => f k (s x k))
  rw [Fintype.sum_prod_type, h.sum_joint] at l3
  simp only [univ_unique, sum_singleton, one_mul, mul_assoc (μ2 F F' a c _), ← mul_sum] at l3
  have tu : ∀ k e x, S.tvU (f k) (shiftT e T) (f k (s x k))
      ≤ ⨆ x, dU (shiftT e T) (rkOf π π' ι k (f k (s x k))) S.joint := fun k e x => by
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) x)
    have := tv_le_dU (T := shiftT e T) G.T0.map (rkOf π π' ι k (f k (s x k))) S.joint j1
    simp only [tvU, hfr]
    exact this
  have η0 : ∀ k T e' t, 0 ≤ S.η (f k) T e' t := fun _ _ _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (h.rand0 _ _) (abs_nonneg _)
  have et : ∀ x, ∑ k, μ2 F F' a c k * ∑ e, unif Y e * ∑ e', unif Y e' * S.η (f k) (shiftT e T) e' (f k (s x k))
      ≤ ν * Real.sqrt (colp ζ D1 + colp ζ' D1)
          + 2 * Real.sqrt (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) / ∑ r, S.ρ r := fun x => by
    refine η_avg h hρ1 D1' hg hμ f _ G.T0 (fun r => ?_) ?_
    · have := h_var h hμ f (fun k => f k (s x k)) σ D1 D2 h1.nonneg h2.nonneg hD
        (fun k x => (k.1 *ᵥ ζ x, k.2 *ᵥ ζ' x)) ι2 hf ν hν _
        (fun _ _ => add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (bad_two ζ ζ') r
      simpa only [mul_add, sum_add_distrib, colp] using this
    · simp only [hfr]
      refine (mass_var hμ (fun k => f k (s x k)) (fun k x => (k.1 *ᵥ π x, k.2 *ᵥ π' x)) ι G.T0 G.tile _
        (fun _ _ => add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (bad_two π π') p1 S.joint h.joint0 hj
        G.c1 G.c2).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have a1 := colp_fibre π univ n1 G.fib1 p1 (fun x hx => absurd (mem_univ x) hx)
      have a2 := colp_fibre π' univ n1 G.fib1' p1 (fun x hx => absurd (mem_univ x) hx)
      simp only [mul_add, sum_add_distrib]
      unfold colp at a1 a2
      linarith
  have et' : ∑ k, μ2 F F' a c k * ∑ e, unif Y e * ∑ e', unif Y e' *
      ((∑ x, S.η (f k) (shiftT e T) e' (f k (s x k))) / S.pmin)
      ≤ Fintype.card I * (ν * Real.sqrt (colp ζ D1 + colp ζ' D1)
          + 2 * Real.sqrt (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) / ∑ r, S.ρ r) / S.pmin := by
    simp only [← mul_div_assoc _ _ S.pmin, ← sum_div]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) ((sum_le_sum fun x (_ : x ∈ univ) => et x).trans
      (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul])))) p0.le
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_comm]
    refine congrArg _ (sum_congr rfl fun e _ => ?_)
    rw [← mul_sum, sum_comm]
    simp only [← mul_sum]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left l3 zero_le_two)) et')
  unfold meanKeyOffsets
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.nonneg k)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hY.nonneg e)
  refine (unl_fixed h (f k) (shiftT e T) (P k) (hP k) _ _ (u k e) (u' k e) M1 M2 (hu k e) (hu' k e) hM1 hM2
    (mu k e) (χ k e) (hχ k e) (j k e) (φ k e) (hφ k e)).trans ?_
  rw [add_right_comm, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun e' _ => ?_) (by linarith [tu k e (i k e), tu k e (i' k e)])
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hY.nonneg e')
  simp only [err, ← add_div _ _ S.pmin]
  refine div_le_div_of_nonneg_right ?_ p0.le
  have sl := fun x => single_le_sum (f := fun x => S.η (f k) (shiftT e T) e' (f k (s x k)))
    (fun _ _ => η0 _ _ _ _) (mem_univ x)
  linarith [sl (i k e), sl (i' k e)]
end Bounds
end LS
end ListRejectionSig.ListSignerMasking
#print axioms ListRejectionSig.ListSignerMasking.LS.marg_orbit
#print axioms ListRejectionSig.ListSignerMasking.LS.ratio_grid
#print axioms ListRejectionSig.ListSignerMasking.LS.sim_fixed
#print axioms ListRejectionSig.ListSignerMasking.LS.h_var
#print axioms ListRejectionSig.ListSignerMasking.LS.η_avg
#print axioms ListRejectionSig.ListSignerMasking.LS.unlink_one_action
