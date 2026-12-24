import Quantum.Weak.Statement
import Quantum.Puncture.Proof.Top
/-! # Weights of runs with weak tests, and one layer of the search under weak tests -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift M_measure measure measure_keeps pr ind part_eq)
open scoped ENNReal
variable {Q G α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-! ## The trial -/
/-- The vector with its part on P scaled by w. -/
def scale (w : ℝ) (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : S.Basis → ℂ := fun z => if P z then (w : ℂ) * ψ z else ψ z
theorem trial_zero (w : ℝ) (P : S.Basis → Prop) (ψ) : trial w P 0 *ᵥ ψ = scale w P ψ := by
  funext z; simp only [trial, mulVec_diagonal, scale]; split_ifs <;> simp
theorem trial_one (w : ℝ) (P : S.Basis → Prop) (ψ) : trial w P 1 *ᵥ ψ = ((√(1 - w ^ 2) : ℝ) : ℂ) • cut P ψ := by
  funext z; simp only [trial, mulVec_diagonal, cut, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
theorem scale_one (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : scale 1 P ψ = ψ := by funext z; simp [scale]
theorem scale_eq (w : ℝ) (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : scale w P ψ = cut (¬ P ·) ψ + (w : ℂ) • cut P ψ := by
  funext z; simp only [scale, cut, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
theorem trial_keeps {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (P : S.Basis → Prop) : ∑ o, (trial w P o)ᴴ * trial w P o = 1 := by
  have r : (√(1 - w ^ 2)) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by nlinarith)
  simp only [Fin.sum_univ_two, trial, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_add]
  ext z z'
  by_cases e : z = z'
  · subst e
    simp only [diagonal_apply_eq, one_apply_eq]
    by_cases p : P z
    · have : ((w : ℂ)) * (w : ℂ) + ((√(1 - w ^ 2) : ℝ) : ℂ) * ((√(1 - w ^ 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, r]; simp
      simpa [p, Complex.conj_ofReal] using this
    · simp [p]
  · simp [diagonal_apply_ne _ e, one_apply_ne e]

/-! ## Weights -/
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
/-- The weight on the set meet at the layers of the run with pass w on meet, where a classical call in halt stops. -/
def wt (meet halt : σ → Q → Prop) (w : ℝ) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * wt meet halt w (k y) ψ s e
  | .ask x k, ψ, s, e => if halt s x then 0 else ∑' r, lawWith E (h x s) e r * wt meet halt w (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, wt meet halt w (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => M (cut (Meets (meet s) l f) ψ) +
      wt meet halt w k (shift l (adds val h f s e) (scale w (Meets (meet s) l f) ψ)) s e

theorem M_trial_one (w : ℝ) (hw : w ^ 2 ≤ 1) (P : S.Basis → Prop) (ψ : S.Basis → ℂ) :
    M (trial w P 1 *ᵥ ψ) = .ofReal (1 - w ^ 2) * M (cut P ψ) := by
  rw [trial_one, M, M, mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith),
    ENNReal.ofReal_mul (by linarith)]
/-- The chance of a find is (1 - w²) times the weight of the tested run. -/
theorem fm_found {w : ℝ} (hw : w ^ 2 ≤ 1) (hit stop : σ → Q → Prop) (t : Tree S Q R α) (ψ s e) :
    fm E val (weak h fin hit stop w t s) (isFound true) ψ e =
      .ofReal (1 - w ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => simp [weak, wt, fm_after, fm_ret]
  | draw p k ih => simp only [weak, wt, fm_draw, ih, ← wsum_mul]
  | ask x k ih =>
    by_cases a : hit s x
    · simp [weak, wt, a, fm_ret]
    · by_cases b : stop s x
      · simp [weak, wt, a, b, fm_ret]
      · simp only [weak, wt, a, b, if_false, or_self, fm_after, ih, ← wsum_mul]
  | act m op k ih => simp only [weak, wt, fm_act, ih, Finset.mul_sum]
  | layer l f k ih =>
    rw [weak, fm_act, Fin.sum_univ_two, wt, mul_add]
    simp only [fm_layer, fm_ret, isFound_found, if_true, one_mul, ih, trial_zero, M_trial_one w hw]
    rw [add_comm]

/-! ## One layer of the search -/
theorem cut_shift (P : (Fin S.K → S.X) → Prop) (l v) (ψ : S.Basis → ℂ) :
    cut (fun z => P z.1) (shift l v ψ) = shift l v (cut (fun z => P z.1) ψ) := by
  funext z; simp only [cut, shift]
theorem mass_split (P : S.Basis → Prop) {x y : S.Basis → ℂ} (hx : cut P x = 0) (hy : cut (¬ P ·) y = 0) :
    mass (x + y) = mass x + mass y := by
  have a := mass_cut_add P (x + y); have b := mass_cut_add P x; have c := mass_cut_add P y
  have e1 : cut P (x + y) = cut P y := by funext z; have := congrFun hx z; simp only [cut, Pi.add_apply] at this ⊢; split_ifs at this ⊢ <;> simp_all
  have e2 : cut (¬ P ·) (x + y) = cut (¬ P ·) x := by funext z; have := congrFun hy z; simp only [cut, Pi.add_apply] at this ⊢; split_ifs at this ⊢ <;> simp_all
  rw [e1, e2] at a; rw [hx, mass_zero, zero_add] at b; rw [hy, mass_zero, add_zero] at c
  linarith
theorem sqrt_mass_add (x y : S.Basis → ℂ) : √(mass (x + y)) ≤ √(mass x) + √(mass y) :=
  sqrt_le_of_linear (mass_nonneg x) (mass_nonneg y) fun t ht => mass_add_le x y ht
/-- A layer moves the tested run v and the untested run u apart by at most the parts on the set. -/
theorem layer_gap {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) (P : (Fin S.K → S.X) → Prop) (l : Finset (Fin S.K)) (vh vu : S.X → S.V)
    (same : ∀ y, ¬ P y → ∀ i ∈ l, vh (y i) = vu (y i)) (u v : S.Basis → ℂ) :
    mass (shift l vh (scale w (fun z => P z.1) v) - shift l vu u) + (1 - w ^ 2) / 2 * mass (cut (fun z => P z.1) v) ≤
      mass (v - u) + 2 * (1 + w) / (1 - w) * mass (cut (fun z => P z.1) u) := by
  set Pz : S.Basis → Prop := fun z => P z.1
  set a := √(mass (cut Pz u)); set b := √(mass (cut Pz v))
  have sp (x : S.Basis → ℂ) : x = cut (¬ Pz ·) x + cut Pz x := by funext z; simp only [cut, Pi.add_apply]; split_ifs <;> simp
  have sh : shift l vu (cut (¬ Pz ·) u) = shift l vh (cut (¬ Pz ·) u) :=
    (shift_cut (P := fun y => ¬ P y) (fun y hy i hi => (same y hy i hi).symm) u)
  set X := (w : ℂ) • shift l vh (cut Pz v) - shift l vu (cut Pz u)
  have eq : shift l vh (scale w Pz v) - shift l vu u = shift l vh (cut (¬ Pz ·) (v - u)) + X := by
    rw [scale_eq, shift_add, shift_smul]
    conv_lhs => rw [sp u, shift_add, sh]
    rw [cut_sub, shift_sub]; simp only [X]; abel
  have hX : cut (¬ Pz ·) X = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, not_true, if_false, Pi.zero_apply]
    · simp only [X, cut, Pz, hz, not_false_iff, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift, if_false, mul_zero,
        sub_zero, Pi.zero_apply]
  have hY : cut Pz (shift l vh (cut (¬ Pz ·) (v - u))) = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, if_true, shift, not_true, if_false, Pi.zero_apply]
    · simp only [cut, Pz, hz, if_false, Pi.zero_apply]
  have hsplit : mass (shift l vh (cut (¬ Pz ·) (v - u)) + X) = mass (cut (¬ Pz ·) (v - u)) + mass X := by
    rw [mass_split Pz hY hX, mass_shift]
  have mX : √(mass X) ≤ w * b + a := by
    have := sqrt_mass_add ((w : ℂ) • shift l vh (cut Pz v)) (-shift l vu (cut Pz u))
    rw [← sub_eq_add_neg] at this
    refine this.trans (le_of_eq ?_)
    rw [mass_smul, mass_neg, mass_shift, mass_shift, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
  have mD : |b - a| ≤ √(mass (cut Pz (v - u))) := by
    rw [cut_sub]
    have t1 := sqrt_mass_add (cut Pz v - cut Pz u) (cut Pz u); simp only [sub_add_cancel] at t1
    have t2 := sqrt_mass_add (cut Pz u - cut Pz v) (cut Pz v); simp only [sub_add_cancel] at t2
    rw [← mass_neg (cut Pz u - cut Pz v), neg_sub] at t2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have tot := mass_cut_add Pz (v - u)
  have sq1 : mass X ≤ (w * b + a) ^ 2 := by
    rw [← Real.sq_sqrt (mass_nonneg X)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) mX 2
  have sq2 : (b - a) ^ 2 ≤ mass (cut Pz (v - u)) := by
    rw [← sq_abs, ← Real.sq_sqrt (mass_nonneg (cut Pz (v - u)))]; exact pow_le_pow_left₀ (abs_nonneg _) mD 2
  have ea : mass (cut Pz u) = a ^ 2 := (Real.sq_sqrt (mass_nonneg _)).symm
  have eb : mass (cut Pz v) = b ^ 2 := (Real.sq_sqrt (mass_nonneg _)).symm
  have key : (w * b + a) ^ 2 - (b - a) ^ 2 + (1 - w ^ 2) / 2 * b ^ 2 ≤ 2 * (1 + w) / (1 - w) * a ^ 2 := by
    have p : 0 < 1 - w := by linarith
    have e : 2 * (1 + w) / (1 - w) * a ^ 2 - ((w * b + a) ^ 2 - (b - a) ^ 2 + (1 - w ^ 2) / 2 * b ^ 2) =
        (1 + w) / (2 * (1 - w)) * ((1 - w) * b - 2 * a) ^ 2 := by field_simp; ring
    have : 0 ≤ (1 + w) / (2 * (1 - w)) * ((1 - w) * b - 2 * a) ^ 2 := by positivity
    linarith
  rw [eq, hsplit, ea, eb]
  have := mass_cut_add Pz (v - u)
  linarith

/-- A layer moves the two runs apart by at most twice the root of the untested run's part on the set. -/
theorem layer_dist {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (P : (Fin S.K → S.X) → Prop) (l : Finset (Fin S.K)) (vh vu : S.X → S.V)
    (same : ∀ y, ¬ P y → ∀ i ∈ l, vh (y i) = vu (y i)) (u v : S.Basis → ℂ) :
    √(mass (shift l vh (scale w (fun z => P z.1) v) - shift l vu u)) ≤ √(mass (v - u)) + 2 * √(mass (cut (fun z => P z.1) u)) := by
  set Pz : S.Basis → Prop := fun z => P z.1
  set a := √(mass (cut Pz u)); set b := √(mass (cut Pz v))
  have sp (x : S.Basis → ℂ) : x = cut (¬ Pz ·) x + cut Pz x := by funext z; simp only [cut, Pi.add_apply]; split_ifs <;> simp
  have sh : shift l vu (cut (¬ Pz ·) u) = shift l vh (cut (¬ Pz ·) u) :=
    (shift_cut (P := fun y => ¬ P y) (fun y hy i hi => (same y hy i hi).symm) u)
  set X := (w : ℂ) • shift l vh (cut Pz v) - shift l vu (cut Pz u)
  have eq : shift l vh (scale w Pz v) - shift l vu u = shift l vh (cut (¬ Pz ·) (v - u)) + X := by
    rw [scale_eq, shift_add, shift_smul]
    conv_lhs => rw [sp u, shift_add, sh]
    rw [cut_sub, shift_sub]; simp only [X]; abel
  have hX : cut (¬ Pz ·) X = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, not_true, if_false, Pi.zero_apply]
    · simp only [X, cut, Pz, hz, not_false_iff, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift, if_false, mul_zero,
        sub_zero, Pi.zero_apply]
  have hY : cut Pz (shift l vh (cut (¬ Pz ·) (v - u))) = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, if_true, shift, not_true, if_false, Pi.zero_apply]
    · simp only [cut, Pz, hz, if_false, Pi.zero_apply]
  have hsplit : mass (shift l vh (cut (¬ Pz ·) (v - u)) + X) = mass (cut (¬ Pz ·) (v - u)) + mass X := by
    rw [mass_split Pz hY hX, mass_shift]
  have mX : √(mass X) ≤ w * b + a := by
    have := sqrt_mass_add ((w : ℂ) • shift l vh (cut Pz v)) (-shift l vu (cut Pz u))
    rw [← sub_eq_add_neg] at this
    refine this.trans (le_of_eq ?_)
    rw [mass_smul, mass_neg, mass_shift, mass_shift, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
  have mB : b ≤ √(mass (cut Pz (v - u))) + a := by
    rw [cut_sub]
    have t1 := sqrt_mass_add (cut Pz v - cut Pz u) (cut Pz u); simp only [sub_add_cancel] at t1
    exact t1
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  set m0 := mass (cut (¬ Pz ·) (v - u)); set m1 := mass (cut Pz (v - u))
  have m00 : 0 ≤ m0 := mass_nonneg _; have m10 : 0 ≤ m1 := mass_nonneg _
  have tot : m1 + m0 = mass (v - u) := mass_cut_add Pz (v - u)
  have sX : √(mass X) ≤ √m1 + 2 * a := by nlinarith [mul_le_mul_of_nonneg_right h1 b0]
  rw [eq, hsplit, ← tot]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e1 := Real.sq_sqrt (mass_nonneg X); have e2 := Real.sq_sqrt m10; have e3 := Real.sq_sqrt (add_nonneg m10 m00)
  have s1 : √m1 ≤ √(m1 + m0) := Real.sqrt_le_sqrt (by linarith)
  have sq : mass X ≤ (√m1 + 2 * a) ^ 2 := by rw [← e1]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) sX 2
  nlinarith [Real.sqrt_nonneg m1, Real.sqrt_nonneg (m1 + m0), mul_le_mul_of_nonneg_right s1 a0]
/-- The same in the form of a potential with x + 1 in place of x. -/
theorem step_dist {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (P : (Fin S.K → S.X) → Prop) (l : Finset (Fin S.K)) (vh vu : S.X → S.V)
    (same : ∀ y, ¬ P y → ∀ i ∈ l, vh (y i) = vu (y i)) (u v : S.Basis → ℂ) {x D : ℝ} (hx : 0 < x) (hD : 0 ≤ D) :
    D / (x + 1) * mass (shift l vh (scale w (fun z => P z.1) v) - shift l vu u) ≤
      D / x * mass (v - u) + 4 * D * mass (cut (fun z => P z.1) u) := by
  have ld := layer_dist h0 h1 P l vh vu same u v
  set m' := mass (shift l vh (scale w (fun z => P z.1) v) - shift l vu u)
  set m := mass (v - u); set A := mass (cut (fun z => P z.1) u)
  have m0 : 0 ≤ m := mass_nonneg _; have A0 : 0 ≤ A := mass_nonneg _; have m'0 : 0 ≤ m' := mass_nonneg _
  have sq : m' ≤ (√m + 2 * √A) ^ 2 := by rw [← Real.sq_sqrt m'0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ld 2
  have amgm : (√m + 2 * √A) ^ 2 ≤ (1 + 1 / x) * m + (1 + x) * (4 * A) := by
    have e1 := Real.sq_sqrt m0; have e2 := Real.sq_sqrt A0
    have key : x * (√m + 2 * √A) ^ 2 ≤ x * ((1 + 1 / x) * m + (1 + x) * (4 * A)) := by
      have : x * ((1 + 1 / x) * m + (1 + x) * (4 * A)) = (x + 1) * m + x * (1 + x) * (4 * A) := by field_simp
      have gen : ∀ a b : ℝ, x * (a + 2 * b) ^ 2 ≤ (x + 1) * a ^ 2 + x * (1 + x) * (4 * b ^ 2) := fun a b => by
        nlinarith [sq_nonneg (a - 2 * x * b)]
      have := gen (√m) (√A)
      rw [e1, e2] at this
      linarith
    exact le_of_mul_le_mul_left key hx
  have p : 0 < x + 1 := by linarith
  calc D / (x + 1) * m' ≤ D / (x + 1) * ((1 + 1 / x) * m + (1 + x) * (4 * A)) :=
        mul_le_mul_of_nonneg_left (sq.trans amgm) (div_nonneg hD p.le)
    _ = D / x * m + 4 * D * A := by field_simp; ring
end Quantum.Weak
