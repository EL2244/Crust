import RandomOracleHop

/-! One spend in a finite model: the set-up, and the step from one accepted trial to a law that has no key. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking

variable {R M Y W J C K : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype M]
  [AddCommGroup Y] [Module R Y] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype K]

/-- key-independent and A-independent data -/
structure Setup (R M Y W J C : Type*) where
  ι : C → R          -- challenge set
  hi : Y → W
  T : Finset Y
  D : M → ℝ          -- law of y
  ρ : M → ℝ          -- law of r restricted to the spectral-norm event; total mass the probability of that event
  Mr : ℝ             -- rejection constant M

namespace Setup
variable (S : Setup R M Y W J C)

noncomputable def acc (s y : M) (c : C) : ℝ := min 1 (S.D (y + S.ι c • s) / (S.Mr * S.D y))
/-- Rand(t): r conditioned on rk ∈ T and on the spectral-norm event -/
noncomputable def rand (f : M →ₗ[R] Y) (t : Y) (r : M) : ℝ :=
  (if t + f r ∈ S.T then S.ρ r else 0) / ∑ r, if t + f r ∈ S.T then S.ρ r else 0

noncomputable def src (s : M) (v : C × M) : ℝ := unif C v.1 * S.D (v.2 - S.ι v.1 • s)
noncomputable def tgt (v : C × M) : ℝ := unif C v.1 * S.D v.2
/-- delta = E_c sum_z (D(z) - M D(z - c s))_+ -/
noncomputable def δ (s : M) : ℝ := delta (S.src s) S.tgt S.Mr
/-- joint weight of (r, (c, Z)), Z = z + c r, on the spectral-norm event -/
noncomputable def joint (v : M × (C × M)) : ℝ := S.ρ v.1 * (unif C v.2.1 * S.D (v.2.2 - S.ι v.2.1 • v.1))

structure OK (s : M) : Prop where
  D : IsLaw S.D
  ρ0 : ∀ r, 0 ≤ S.ρ r
  ρ1 : 0 < ∑ r, S.ρ r
  M : 0 < S.Mr
  T : S.T.Nonempty
  δ : S.δ s < 1

theorem shift_sum (F : M → ℝ) (v : M) : ∑ z, F z = ∑ y, F (y + v) :=
  (Equiv.sum_comp (Equiv.addRight v) F).symm

variable {S} {s : M}

theorem trial_eq (c : C) (y : M) :
    S.src s (c, y + S.ι c • s) * min 1 (S.tgt (c, y + S.ι c • s) / (S.Mr * S.src s (c, y + S.ι c • s)))
      = unif C c * (S.D y * S.acc s y c) := by
  have : unif C c ≠ 0 := by unfold unif; positivity
  simp only [src, tgt, acc, add_sub_cancel_right, mul_assoc]
  rw [mul_left_comm S.Mr, mul_div_mul_left _ _ this]

theorem pacc_pbar : pacc (S.src s) S.tgt S.Mr = pbar S.D (S.acc s) := by
  simp only [pacc, pbar, Fintype.sum_prod_type, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [shift_sum _ (S.ι c • s)]
  exact sum_congr rfl fun y _ => by rw [trial_eq]; ring

theorem OK.tgt (h : S.OK s) : IsLaw S.tgt := by
  classical exact (unif_isLaw (Y := C)).prod h.D
theorem OK.src0 (h : S.OK s) (v : C × M) : 0 ≤ S.src s v :=
  mul_nonneg ((unif_isLaw (Y := C)).nonneg _) (h.D.nonneg _)
theorem OK.pbar (h : S.OK s) : pbar S.D (S.acc s) = (1 - S.δ s) / S.Mr := by
  rw [← pacc_pbar, pacc_eq h.src0 h.tgt h.M]; rfl
theorem OK.acc0 (h : S.OK s) (y : M) (c : C) : 0 ≤ S.acc s y c :=
  le_min zero_le_one (div_nonneg (h.D.nonneg _) (mul_nonneg h.M.le (h.D.nonneg _)))
theorem OK.rand0 (h : S.OK s) (f : M →ₗ[R] Y) (t : Y) (r : M) : 0 ≤ S.rand f t r := by
  have : ∀ r, 0 ≤ if t + f r ∈ S.T then S.ρ r else 0 := fun r => by
    split_ifs; exacts [h.ρ0 r, le_rfl]
  exact div_nonneg (this r) (sum_nonneg fun r _ => this r)
theorem rand1 (f : M →ₗ[R] Y) (t : Y) : ∑ r, S.rand f t r ≤ 1 := by
  unfold rand; rw [← sum_div]; exact div_self_le_one _
theorem OK.joint0 (h : S.OK s) (v : M × (C × M)) : 0 ≤ S.joint v :=
  mul_nonneg (h.ρ0 _) (mul_nonneg ((unif_isLaw (Y := C)).nonneg _) (h.D.nonneg _))

theorem sum_src (r : M) (G : C × M → ℝ) :
    ∑ v : C × M, unif C v.1 * S.D (v.2 - S.ι v.1 • r) * G v
      = ∑ v, S.tgt v * G (v.1, v.2 + S.ι v.1 • r) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [shift_sum _ (S.ι c • r)]
  simp [tgt]

theorem OK.sum_joint (h : S.OK s) (w : M → Prop) [DecidablePred w] :
    ∑ v : M × (C × M), (if w v.1 then S.joint v else 0) = ∑ r, if w r then S.ρ r else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  by_cases hw : w r
  · have := sum_src (S := S) r (fun _ => 1)
    simp only [mul_one, h.tgt.sum] at this
    simp only [hw, ite_true, joint, ← mul_sum, this, mul_one]
  · simp [hw]

theorem OK.sum_joint' (h : S.OK s) : ∑ v, S.joint v = ∑ r, S.ρ r := by
  simpa using h.sum_joint (fun _ => True)

/-- the quantity bounded by eps_U, for one A -/
noncomputable def tvU (S : Setup R M Y W J C) (f : M →ₗ[R] Y) (s : M) : ℝ :=
  tv (push (fun z : M × (C × M) => (f s + f z.1, z.2)) (condT (fun _ r => f s + f r) S.T S.joint))
     (fun v => unifOn S.T v.1 * (marg S.joint v.2 / ∑ z, S.joint z))

theorem hop_to_keyfree (h : S.OK s) (f : M →ₗ[R] Y) (Ψ : Y × (C × M) → ℝ) (Ψb : ∀ v, |Ψ v| ≤ 1 / 2) :
    |∑ r, S.rand f (f s) r * ∑ v, accepted (S.src s) S.tgt S.Mr v * Ψ (f s + f r, (v.1, v.2 + S.ι v.1 • r))
      - ∑ v : Y × (C × M), unifOn S.T v.1 * (marg S.joint v.2 / ∑ z, S.joint z) * Ψ v|
      ≤ S.δ s + S.tvU f s := by
  set E1 := ∑ r, S.rand f (f s) r * ∑ v, accepted (S.src s) S.tgt S.Mr v *
      Ψ (f s + f r, (v.1, v.2 + S.ι v.1 • r)) with hE1
  set E2 := ∑ r, S.rand f (f s) r * ∑ v, S.tgt v * Ψ (f s + f r, (v.1, v.2 + S.ι v.1 • r)) with hE2
  have b : |E1 - E2| ≤ S.δ s :=
    avg_abs_le _ _ _ _ (h.rand0 _ _) (rand1 _ _) delta_nonneg fun r =>
      (test_le_tv _ _ _ fun v => Ψb _).trans (tv_accepted h.src0 h.tgt h.M)
  have c := test_le_tv (push (fun z : M × (C × M) => (f s + f z.1, z.2))
              (condT (fun _ r => f s + f r) S.T S.joint))
           (fun v => unifOn S.T v.1 * (marg S.joint v.2 / ∑ z, S.joint z)) Ψ Ψb
  have c1 : ∑ v, push (fun z : M × (C × M) => (f s + f z.1, z.2))
              (condT (fun _ r => f s + f r) S.T S.joint) v * Ψ v = E2 := by
    rw [sum_push, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_src r (fun v => Ψ (f s + f r, v)), mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [condT, rand]
    rw [h.sum_joint (fun r => f s + f r ∈ S.T)]
    split_ifs
    · simp only [joint]; ring
    · simp
  rw [c1] at c
  exact (abs_sub_le _ E2 _).trans (add_le_add b c)

/-- the signer of an output (s = 0, M = 1) never rejects -/
theorem output_delta : ({S with Mr := 1} : Setup R M Y W J C).δ 0 = 0 := by
  simp [δ, delta, src, tgt]

end Setup

end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.Setup.output_delta
