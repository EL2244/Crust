import Quantum.Weak.Statement.Sharp
import Quantum.Weak.Proof.SharpCore
import Quantum.Weak.Proof.PairsTop
import Quantum.Weak.Proof.Ends
/-! # The sharp walk: proofs -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr pr_nonneg)
open scoped ENNReal

theorem lam_root {p p' : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam > 0, lam * p + 1 / lam * p' ≤ 2 * (√p * √p') + δ * (√p + √p') := by
  have a := Real.sqrt_nonneg p; have b := Real.sqrt_nonneg p'
  refine ⟨(√p' + δ) / (√p + δ), by positivity, ?_⟩
  have one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (y + δ) / (x + δ) * x ^ 2 ≤ (y + δ) * x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (add_nonneg hy hδ.le) (mul_nonneg hx hδ.le)]
  have h1 := one a b; have h2 := one b a
  rw [Real.sq_sqrt hp] at h1; rw [Real.sq_sqrt hp'] at h2
  rw [one_div_div]; linarith
theorem joint_real {p q p' q' X : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p') (hq' : 0 ≤ q')
    (key : ∀ lam > 0, ∀ lam' > 0, p + q + (p' + q') ≤ X + (lam * p + lam' * q + (1 / lam * p' + 1 / lam' * q'))) :
    ‖(⟨√p, √q⟩ : ℂ) - ⟨√p', √q'⟩‖ ≤ √X := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have S : 0 < √p + √p' + (√q + √q') + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨l, hl, h1⟩ := lam_root hp hp' (div_pos hη S)
  obtain ⟨l', hl', h2⟩ := lam_root hq hq' (div_pos hη S)
  have e : η / (√p + √p' + (√q + √q') + 1) * (√p + √p' + (√q + √q') + 1) = η := div_mul_cancel₀ _ S.ne'
  nlinarith [key l hl l' hl', Real.mul_self_sqrt hp, Real.mul_self_sqrt hq, Real.mul_self_sqrt hp', Real.mul_self_sqrt hq', div_pos hη S]
theorem unit_gap {z z' : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) (hz' : z'.re ^ 2 + z'.im ^ 2 = 1) : |z.re ^ 2 - z'.re ^ 2| ≤ ‖z - z'‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |> abs_le.2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  set a := z.re; set b := z.im; set c := z'.re; set d := z'.im
  have e : 2 * (a ^ 2 - c ^ 2) = (a - c) * (a + c) - (b - d) * (b + d) := by linarith
  have cs : ((a - c) * (a + c) - (b - d) * (b + d)) ^ 2 ≤ ((a - c) ^ 2 + (b - d) ^ 2) * ((a + c) ^ 2 + (b + d) ^ 2) := by
    nlinarith [sq_nonneg ((a - c) * (b + d) + (b - d) * (a + c))]
  have : (a + c) ^ 2 + (b + d) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  rw [← e] at cs
  nlinarith [mul_le_mul_of_nonneg_left this (add_nonneg (sq_nonneg (a - c)) (sq_nonneg (b - d)))]
theorem tanh_add' (x y : ℝ) : Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have c := Real.cosh_pos x; have c' := Real.cosh_pos y; have s := Real.cosh_pos (x + y)
  rw [Real.cosh_add] at s
  simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]; field_simp
theorem sigma_sq (s : ℝ) : sigma s ^ 2 = 4 * Real.tanh (s / 2) ^ 2 / (1 - Real.tanh (s / 2) ^ 4) := by
  have c := Real.cosh_pos (s / 2); have c' := Real.cosh_pos s
  have u := Real.cosh_sq (s / 2)
  have e1 : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by rw [← Real.sinh_two_mul]; ring_nf
  have e2 : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by rw [← Real.cosh_two_mul]; ring_nf
  have e3 : 1 - Real.tanh (s / 2) ^ 4 = Real.cosh s / Real.cosh (s / 2) ^ 4 := by
    rw [Real.tanh_eq_sinh_div_cosh, e2]; field_simp
    linear_combination (Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2) * u
  rw [sigma, div_pow, Real.sq_sqrt c'.le, e3, Real.tanh_eq_sinh_div_cosh, e1]; field_simp; ring
theorem sigma_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ sigma s := div_nonneg (Real.sinh_nonneg_iff.2 hs) (Real.sqrt_nonneg _)

variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
theorem val_two (hit stop : L.σ → Q → Prop) (w : ℝ) (V V' : Verdict α' → Prop) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (pterm L A i hit stop w fun v => ENNReal.ofReal x * Textbook.ind V v + ENNReal.ofReal y * Textbook.ind V' v).val E L.ν =
      .ofReal (x * outcome L E i A hit stop w V + y * outcome L E i A hit stop w V') := by
  have e (W : Verdict α' → Prop) := val_pterm (L := L) (E := E) (i := i) (A := A) hit stop w W
  have p0 (W) : 0 ≤ outcome L E i A hit stop w W := chance_nonneg _ _
  rw [ENNReal.ofReal_add (mul_nonneg hx (p0 V)) (mul_nonneg hy (p0 V')), ENNReal.ofReal_mul hx,
    ENNReal.ofReal_mul hy, outcome, outcome, ← e, ← e]
  exact (wsum_add _ _ _).trans (congrArg₂ _ (wsum_mul _ _ _) (wsum_mul _ _ _))
/-- A bound on the distance of two runs on each table, by the finds at a third pass, passes to points. -/
theorem point_le (F : Fits L E A o c a k q d n) (hit stop : L.σ → Q → Prop) {w w' z C : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) (hw' : 0 ≤ w' ∧ w' ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hC : 0 ≤ C) {V : Verdict α' → Prop} (hV : ¬ V (.found true))
    (H : ∀ {ε : Type} (E' : (y : Q' ⊕ L.Z) → ε → PMF (Two R' L.V y × ε)) val j s e, dd E' val L.host hit stop w w' (A.tree j) s A.start A.start e ≤
      .ofReal C * fm E' val (weak L.host L.last hit stop z (A.tree j) s) (isFound true) A.start e) :
    ‖point L E i A hit stop w V - point L E i A hit stop w' V‖ ≤ √(C * found L E i A hit stop z) := by
  let V' (v : Verdict α') : Prop := ¬ V v ∧ v ≠ .found true
  let φ (x y : ℝ) (v : Verdict α') : ℝ≥0∞ := ENNReal.ofReal x * Textbook.ind V v + ENNReal.ofReal y * Textbook.ind V' v
  have p0 (w W) : 0 ≤ outcome L E i A hit stop w W := chance_nonneg _ _
  have f0 : 0 ≤ found L E i A hit stop z := chance_nonneg _ _
  refine joint_real (p0 _ _) (p0 _ _) (p0 _ _) (p0 _ _) fun l hl l' hl' => ?_
  have zero : φ 1 1 (.found true) = 0 := by simp [φ, V', Textbook.ind, hV]
  have li := F.lift33 ![pterm L A i hit stop w (φ 1 1), pterm L A i hit stop w' (φ 1 1), pterm L A i hit stop z (isFound true)]
    ![pterm L A i hit stop w (φ l l'), pterm L A i hit stop w' (φ (1 / l) (1 / l')), pterm L A i hit stop z (isFound true)]
    ![1, 1, 0] ![1, 1, .ofReal C] fun E' hs g e => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, at_pterm hs hit stop hw.1 hw.2, at_pterm hs hit stop hw'.1 hw'.2, at_pterm hs hit stop hz.1 hz.2]
      refine wsum3 _ _ _ _ _ _ _ _ _ _ _ _ _ fun r => ?_
      rw [one_mul, one_mul, one_mul, one_mul, zero_mul, add_zero]
      refine (joint _ _ _ _ hit stop zero zero (fun x u v => ?_) _ _ _ _ _).trans ((add_comm _ _).trans_le (add_le_add le_rfl (H ..)))
      by_cases a : V x
      · simpa [φ, V', Textbook.ind, a] using leaf_lam hl u v
      by_cases b : x = .found true
      · simp [φ, V', Textbook.ind, b, hV]
      · simpa [φ, V', Textbook.ind, a, b] using leaf_lam hl' u v
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul, zero_mul, add_zero, φ] at li
  rw [val_two _ _ _ _ _ zero_le_one zero_le_one, val_two _ _ _ _ _ zero_le_one zero_le_one, val_two _ _ _ _ _ hl.le hl'.le,
    val_two _ _ _ _ _ (by positivity) (by positivity), show pterm L A i hit stop z (isFound true) = pterm L A i hit stop z (Textbook.ind _) from rfl,
    val_pterm, ← ENNReal.ofReal_mul hC] at li
  have := p0 w V; have := p0 w V'; have := p0 w' V; have := p0 w' V'
  change _ ≤ _ + ENNReal.ofReal (C * found L E i A hit stop z) at li
  change _ + outcome L E i A hit stop w V' + (_ + outcome L E i A hit stop w' V') ≤
    _ + (_ + l' * outcome L E i A hit stop w V' + (_ + 1 / l' * outcome L E i A hit stop w' V'))
  clear p0
  generalize outcome L E i A hit stop w V = p, outcome L E i A hit stop w V' = r, outcome L E i A hit stop w' V = p',
    outcome L E i A hit stop w' V' = r', found L E i A hit stop z = f at *
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at li
  linarith
theorem midpoint : Midpoint := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop u s V hV hs hu
  have t0 : 0 < Real.tanh (s / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have a0 := tanh_nonneg_p (y := u) (by linarith); have a1 := tanh_lt_one_p u
  refine (point_le F hit stop ⟨tanh_nonneg_p (by linarith), (tanh_lt_one_p _).le⟩ ⟨tanh_nonneg_p (by linarith), (tanh_lt_one_p _).le⟩
    ⟨a0, a1.le⟩ (sq_nonneg (sigma s)) hV fun E' val j x e => ?_).trans_eq ?_
  · have := mid_inv E' val L.host hit stop a0 a1 t0 (tanh_lt_one_p _) (F.counts.2 j) x A.start A.start A.start e
    rw [M_sub_self, ← two_smul ℂ, M_sub_self, mul_zero, zero_add, zero_add, ← sigma_sq, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
      ← fm_found E' val L.host L.last (by nlinarith)] at this
    rwa [tanh_add', sub_eq_add_neg u, tanh_add', Real.tanh_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sigma_nonneg hs.le)]
theorem last_point (F : Fits L E A o c a k q d n) (hit stop : L.σ → Q → Prop) {y : ℝ} (hy : 0 ≤ y) {V : Verdict α' → Prop}
    (hV : ¬ V (.found true)) : ‖point L E i A hit stop 1 V - point L E i A hit stop (Real.tanh y) V‖ ≤
      √d * Real.exp (-y) * √(found L E i A hit stop (Real.tanh y)) := by
  have w0 := tanh_nonneg_p hy; have w1 := tanh_lt_one_p y
  have f0 : 0 ≤ found L E i A hit stop (Real.tanh y) := chance_nonneg _ _
  have a2 : 0 < 1 - Real.tanh y ^ 2 := by nlinarith
  have key (δ : ℝ) (hδ : 0 < δ) : ‖point L E i A hit stop 1 V - point L E i A hit stop (Real.tanh y) V‖ ≤
      √((δ + d) * Real.exp (-(2 * y)) * found L E i A hit stop (Real.tanh y)) :=
    point_le F hit stop ⟨zero_le_one, le_rfl⟩ ⟨w0, w1.le⟩ ⟨w0, w1.le⟩ (by positivity) hV fun E' val j x e => by
      have li := last_inv E' val L.host hit stop w0 w1.le (b := δ + d) (by positivity) (F.counts.2 j) (a := (δ + d) / δ) (by positivity)
        (le_of_eq (by rw [one_div_div]; field_simp)) x A.start A.start e
      rw [M_sub_self, mul_zero, zero_add] at li
      rw [fm_found E' val L.host L.last (by nlinarith), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← exp_ratio, mul_assoc,
        div_mul_cancel₀ _ a2.ne']
      exact li
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt f0, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -y = -(2 * y) by push_cast; ring]
  have := Textbook.limit (x := ‖point L E i A hit stop 1 V - point L E i A hit stop (Real.tanh y) V‖ ^ 2) (y := 0)
    (z := Real.exp (-(2 * y)) * found L E i A hit stop (Real.tanh y)) (d := d) (by positivity) fun δ hδ => by
      have := pow_le_pow_left₀ (norm_nonneg _) (key δ hδ) 2
      rw [Real.sq_sqrt (by positivity)] at this; linarith
  linarith
theorem sharp : Sharp := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop s J V hV hs
  refine ⟨?_, fun ε hε => ?_⟩
  · have chain (m : ℕ) : ‖point L E i A hit stop (Real.tanh (m * s)) V - point L E i A hit stop 0 V‖ ≤
        sigma s * ∑ j ∈ Finset.range m, √(found L E i A hit stop (Real.tanh ((j + 1 / 2) * s))) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have step := midpoint I Q α I' Q' α' R R' L E i A o c a k q d n F hit stop ((m + 1 / 2) * s) s V hV hs
          (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs.le])
        rw [show (m + 1 / 2) * s + s / 2 = ((m + 1 : ℕ) : ℝ) * s by push_cast; ring, show (m + 1 / 2) * s - s / 2 = m * s by ring] at step
        rw [Finset.sum_range_succ, mul_add]
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add step ih).trans_eq (add_comm _ _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (last_point F hit stop (by positivity) hV) (chain J)).trans_eq (add_comm _ _))
  · rw [cost, add_mul, mul_comm (J : ℝ) (sigma s), mul_assoc (sigma s)]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sigma_nonneg hs.le))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hε _ (by positivity))) (by positivity))
    exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => Real.sqrt_le_sqrt (hε _ (by positivity))).trans_eq (by simp)
theorem pr_rest {β : Type} (p : PMF β) (V W : β → Prop) (h : ∀ v, W v → ¬ V v) : pr p V + pr p (fun v => ¬ V v ∧ ¬ W v) + pr p W = 1 := by
  have n (P : β → Prop) := pr_nonneg p P
  have e (P : β → Prop) : ENNReal.ofReal (pr p P) = ∑' b, p b * Textbook.ind P b := by
    rw [Textbook.pr_eq, ENNReal.ofReal_toReal (Textbook.avg_ne_top _ _)]; rfl
  rw [← ENNReal.ofReal_eq_one, ENNReal.ofReal_add (add_nonneg (n _) (n _)) (n _), ENNReal.ofReal_add (n _) (n _), e, e, e, ← wsum_add,
    ← wsum_add, ← psum_const p 1]
  exact tsum_congr fun v => congrArg _ (by by_cases a : V v <;> by_cases b : W v <;> simp_all [Textbook.ind])
theorem unit_point (F : Fits L E A o c a k q d n) (hit stop : L.σ → Q → Prop) (ns : ∀ s x, stop s x → ¬ o x) {V : Verdict α' → Prop}
    (hV : ¬ V (.found true)) : (point L E i A hit stop 1 V).re ^ 2 + (point L E i A hit stop 1 V).im ^ 2 = 1 := by
  have f := (ends _ _ _ _ _ _ _ _ L E i A o c a k q d n F hit stop (fun _ => True) ns).2.2.1
  have := pr_rest (E.law (aside L.ν ((tested L A hit stop 1).shadow i))) V (· = .found true) fun v h => h ▸ hV
  rw [show pr _ (· = Verdict.found true) = 0 from f, add_zero] at this
  exact (congrArg₂ _ (Real.sq_sqrt (chance_nonneg _ _)) (Real.sq_sqrt (chance_nonneg _ _))).trans this
theorem twoHosts : TwoHosts := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h hit stop s J V hp ag ns hV hs x p p'
  have F' : Fits (withHost L h) E A o c a k q d n := ⟨F.counts, hp, F.tabled⟩
  have same (W) : outcome (withHost L h) E i A hit stop 0 W = outcome L E i A hit stop 0 W := by
    rw [(ends _ _ _ _ _ _ _ _ _ E i A o c a k q d n F' hit stop (fun _ => True) ns).2.1,
      (ends _ _ _ _ _ _ _ _ L E i A o c a k q d n F hit stop (fun _ => True) ns).2.1]
    exact blinded _ _ _ _ _ _ _ _ L E i A o c a k q d n F h hit stop W hp fun s x u _ => ag s x u
  have w := (sharp _ _ _ _ _ _ _ _ L E i A o c a k q d n F hit stop s J V hV hs).1
  have w' := (sharp _ _ _ _ _ _ _ _ _ E i A o c a k q d n F' hit stop s J V hV hs).1
  rw [show point (withHost L h) E i A hit stop 0 V = point L E i A hit stop 0 V by simp only [point, same], norm_sub_rev] at w'
  have all : ‖point L E i A hit stop 1 V - point (withHost L h) E i A hit stop 1 V‖ ≤ x :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add w w')
  refine ⟨(Complex.abs_re_le_norm _).trans all, le_trans (le_of_eq ?_) ((unit_gap (unit_point F hit stop ns hV) (unit_point F' hit stop ns hV)).trans all)⟩
  exact congrArg _ (congrArg₂ _ (Real.sq_sqrt (chance_nonneg _ _)).symm (Real.sq_sqrt (chance_nonneg _ _)).symm)
theorem sizes : Sizes := by
  unfold Sizes
  intro s
  have e : Real.exp s = 39 / 8 := Real.exp_log (by norm_num)
  have e' (m : ℕ) : Real.exp (-(m * s)) = (8 / 39) ^ m := by rw [Real.exp_neg, Real.exp_nat_mul, e, ← inv_pow]; norm_num
  have g : sigma s ≤ 1.4651 := by
    rw [sigma, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e, div_le_iff₀ (by positivity)]
    have : (1.59375 : ℝ) ≤ √((39 / 8 + (39 / 8)⁻¹) / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    norm_num at this ⊢; linarith
  have r1 : √(2 ^ 32 : ℝ) = 2 ^ 16 := by rw [show (2 ^ 32 : ℝ) = (2 ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have r2 : √(2 ^ 64 : ℝ) = 2 ^ 32 := by rw [show (2 ^ 64 : ℝ) = (2 ^ 32) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have h7 := e' 7; have h14 := e' 14
  push_cast at h7 h14
  refine ⟨Real.log_pos (by norm_num), ?_, ?_⟩
  · rw [r1, h7]; norm_num at g ⊢; linarith
  · rw [r2, h14]; norm_num at g ⊢; linarith
theorem sharpClaim : SharpClaim := ⟨midpoint, sharp, twoHosts, sizes⟩
end Quantum.Weak
