import RimeCapped.Proof.Any.Rejection.Claims
import RimeCapped.Proof.Prices.Cosets
/-! # The sum of two Gaussians on cosets -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {I : Places ρ.m} {V V' : Centre}

/-- If the ratio of two laws varies by the factor k at most, then it is at most k. -/
theorem ratioLe_of_flat {β : Type} {P Q : PMF β} {r : β → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ z, P z = Q z * r z) (flat : ∀ z z', r z ≤ k * r z') :
    RatioLe k P Q := fun z => by
  have : r z ≤ k := calc
    r z = ∑' z', Q z' * r z := by rw [ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]
    _ ≤ ∑' z', k * P z' := ENNReal.tsum_le_tsum fun z' => by rw [h, mul_left_comm]; exact mul_le_mul_right (flat z z') _
    _ = k := by rw [ENNReal.tsum_mul_left, P.tsum_coe, mul_one]
  rw [h, mul_comm]; exact mul_le_mul_left this _
/-- The variances and the centre of the first term, given the sum. -/
def parallel (V V' : Centre) : Centre := (fun i => V.1 i * V'.1 i / (V.1 i + V'.1 i), fun p => V.2 p * V'.2 p / (V.2 p + V'.2 p))
def middle (V V' u x : Centre) : Centre := (fun i => u.1 i + x.1 i * V.1 i / (V.1 i + V'.1 i), fun p => u.2 p + x.2 p * V.2 p / (V.2 p + V'.2 p))
theorem bell_mul_bell (h : Positive V) (h' : Positive V') (u u' : Centre) (y z : Pair) :
    bell V (cast y - u) * bell V' (cast (z - y) - u') =
      bell (V + V') (cast z - (u + u')) * bell (parallel V V') (cast y - middle V V' u (cast z - (u + u'))) := by
  have one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y z : ℤ) (u u' : ℝ) : dens a (y - u) * dens b ((z - y : ℤ) - u') =
      dens (a + b) (z - (u + u')) * dens (a * b / (a + b)) (y - (u + (z - (u + u')) * a / (a + b))) := by
    rw [← sub_sub (y : ℝ), dens_mul_dens ha hb, ← dens_neg b]
    congr 2; push_cast; ring
  simp only [bell]
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  exact congrArg₂ _ (prod_congr rfl fun i _ => one (h.1 i) (h'.1 i) ..) (prod_congr rfl fun p _ => one (h.2 p) (h'.2 p) ..)
/-- The discrete Gaussian of the variances V and the centre u on the coset of w. -/
def onClass (A : Mat) (V u : Centre) (w : Vec 6 Fq) : PMF Pair :=
  given (indep₂ (fun i => gauss √(V.1 i) (u.1 i)) fun p => gauss √(V.2 p) (u.2 p)) (image A · = w)
theorem sum_ratio (F : RimeCapped.Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (h' : Above κ I V') (hj : Above κ I (parallel V V'))
    (u u' : Centre) (w w' : Vec 6 Fq) : RatioLe (.ofReal κ.e1) ((onClass A V u w).bind fun y => (onClass A V' u' w').map (y + ·))
      (onClass A (V + V') (u + u') (w + w')) := by
  have p := h.positive F; have p' := h'.positive F
  have hs : Above κ I (V + V') := h.mono (fun i => le_add_of_nonneg_right (p'.1 i).le) fun i => le_add_of_nonneg_right (p'.2 i).le
  have c := cosetReal_pos F G h u w; have c' := cosetReal_pos F G h' u' w'; have cs := cosetReal_pos F G hs (u + u') (w + w')
  set K := cosetReal A (V + V') (u + u') (w + w') / (cosetReal A V u w * cosetReal A V' u' w') with hK
  have K0 : 0 ≤ K := div_nonneg cs.le (mul_pos c c').le
  refine ratioLe_of_flat (r := fun z => .ofReal K * .ofReal (cosetReal A (parallel V V') (middle V V' u (cast z - (u + u'))) w)) (fun z => ?_)
    fun z z' => ?_
  · have e (y : Pair) : (onClass A V' u' w').map (y + ·) z = onClass A V' u' w' (z - y) := by
      rw [← mean_ind_eq, mean_map, ← mean_ind_eq]
      exact mean_congr _ fun x _ => ind_congr (by rw [eq_sub_iff_add_eq'])
    rw [PMF.bind_apply, ← (hj.positive F).tsum_coset, ← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [e, onClass, onClass, onClass, p.given_apply u c, p'.given_apply u' c', (hs.positive F).given_apply _ cs, image_sub]
    by_cases a : image A y = w
    · by_cases b : image A z = w + w'
      · rw [if_pos a, if_pos a, if_pos b, if_pos (by rw [a, b, add_sub_cancel_left]), ← ENNReal.ofReal_mul (div_nonneg (bell_nonneg ..) c.le),
          ← ENNReal.ofReal_mul (div_nonneg (bell_nonneg ..) cs.le), ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (bell_nonneg ..) cs.le) K0),
          div_mul_div_comm, bell_mul_bell p p', hK]
        refine congrArg ENNReal.ofReal ?_
        rw [div_mul_div_cancel₀ cs.ne', mul_div_right_comm]
      · rw [if_neg b, if_neg (show ¬ image A z - image A y = w' from fun d => b (by rw [← d, a, add_sub_cancel])), mul_zero, zero_mul, zero_mul]
    · rw [if_neg a, if_neg a, zero_mul, mul_zero]
  · rw [mul_left_comm, ← ENNReal.ofReal_mul (zero_le_one.trans F.one_le_e1)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (cosetReal_ratio F G hj hj ..)) _
theorem lowered_summed (h : ℕ) (I : Places ρ.m) : lowered (ρ := ρ.summed h) 0 I = (h : ℝ) • lowered 0 I := by
  refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
  · simp [lowered, summed]
  · simp only [lowered, summed, var, zero_mul, sub_zero, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

theorem peel : Peel := fun ρ κ F half A G h h1 I u u' w w' => by
  have a := F.above_zero I
  have p := a.positive F
  have h1 : (1 : ℝ) ≤ h := Nat.one_le_cast.2 h1
  have a' : Above κ I ((h : ℝ) • lowered 0 I) :=
    a.mono (fun i => le_mul_of_one_le_left (p.1 i).le h1) fun i => le_mul_of_one_le_left (p.2 i).le h1
  have mid {v : ℝ} (hv : 0 < v) : κ.ζ * v ≤ v * (h * v) / (v + h * v) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hv hv, mul_le_mul_of_nonneg_right half (show 0 ≤ v * (v + h * v) by positivity)]
  have aj : Above κ I (parallel (lowered 0 I) ((h : ℝ) • lowered 0 I)) :=
    ⟨fun i => by simpa [parallel, lowered] using mid F.variances.1, fun i => by simpa [parallel, lowered] using mid (F.var_pos I i)⟩
  have e (k : ℕ) (u w) : onCoset (ρ := ρ.summed k) 0 A u I w = onClass A ((k : ℝ) • lowered 0 I) u w := by rw [← lowered_summed]; rfl
  have := sum_ratio F G a a' aj u u' w w'
  rwa [e, e, Nat.cast_add_one, add_smul, one_smul, add_comm (_ • _)]
end RimeCapped.Any.Teams
