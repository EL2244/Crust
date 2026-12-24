import Ml87.Glaze.Game.Proof.Signing.Plan
import Ml87.Glaze.JointTest.Proof.CosetSum
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Smoothing.Proof.Image
-- A copy of `Glaze.Game.Proof.Signing.Accepts` at the constants of ML-DSA-87.
/-! # Combine accepts released nonces about as often as independent coefficients -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Real Prem
open Finset hiding image pi
open scoped ENNReal
namespace Accepting

/-! ## The marks of the hints -/
/-- The hint bit from `r` to `w`, and whether it leads there. -/
def markOf (w : ZMod 16) (r : Fq) : Bool × Prop := (useHint false r ≠ w, useHint (useHint false r ≠ w) r = w)
theorem hinted_iff (w : High) (r : Common.Vec 8 Fq) :
    Hinted w r ↔ (∀ i, (markOf (w i) (r i)).2) ∧ Common.weight (fun i => (markOf (w i) (r i)).1) ≤ 75 := by
  simp only [Hinted, markOf, highBits_form]
theorem eq_of_cast {a b : ℤ} (h : (a : Fq) = b) (near : |a - b| < 8380417) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h
  simp only [q, Nat.cast_ofNat] at this
  rw [abs_lt] at near
  omega
theorem markOf_eq (w : ZMod 16) {e : ℤ} (h : |e| ≤ 4500000) (h1 : |e| < 261888 ∨ 261888 < |e|) (h2 : |e| < 523776 ∨ 523777 < |e|) :
    markOf w (523776 * (w.val : Fq) + e) = (decide (261888 < |e|), |e| < 523776) := by
  have a : useHint false (523776 * (w.val : Fq) + e) ≠ w ↔ 261888 < |e| := by
    refine ⟨fun ne => h1.resolve_left fun lt => ne ?_, fun lt eq => ?_⟩
    · have hw : w.val < 16 := ZMod.val_lt w
      have v : ((523776 * (w.val : Fq)).val : ℤ) = 523776 * w.val := val_of_int (by push_cast; rfl) (by omega) (by omega)
      have c := decompose_cases (523776 * (w.val : Fq))
      have d : (decompose (523776 * (w.val : Fq))).1 = w.val ∧ (decompose (523776 * (w.val : Fq))).2 = 0 := by omega
      rw [high_stable _ _ (by rw [d.2]; rw [abs_lt] at lt; omega)]
      simp only [useHint_form, Bool.false_eq_true, if_false, d.1, Int.cast_natCast, ZMod.natCast_zmod_val]
    · obtain ⟨l, l0, l1, hl⟩ := high_low (523776 * (w.val : Fq) + e)
      rw [eq] at hl
      obtain rfl := eq_of_cast (add_left_cancel hl) (by rw [abs_le] at h; rw [abs_lt]; omega)
      exact lt.not_ge (abs_le.2 ⟨l0, l1⟩)
  refine Prod.ext (decide_eq_decide.2 a) (propext ⟨fun eq => h2.resolve_right fun lt => ?_, fun lt => ?_⟩)
  · have n := useHint_near (useHint false (523776 * (w.val : Fq) + e) ≠ w) (523776 * (w.val : Fq) + e)
    rw [show useHint _ _ = w from eq, sub_add_cancel_left] at n
    have := eq_of_cast (a := (-(e : Fq)).valMinAbs) (b := -e) (by simp) (by rw [abs_le] at h; rw [abs_lt]; omega)
    rw [lt_abs] at lt
    omega
  · rw [abs_lt] at lt
    exact useHint_back rfl lt.1 lt.2 decide_eq_true_iff
theorem cut (w : ZMod 16) (a : Fq) (κ : ℝ) : Cut (fun y : ℤ => markOf w (a - y)) κ := by
  obtain ⟨y₀, near⟩ : ∃ y₀ : ℤ, ∀ y : ℤ, |y - κ| ≤ 130900 → y₀ ≤ y ∧ y ≤ y₀ + 261800 := ⟨⌈κ - 130900⌉, fun y hy => by
    rw [abs_le] at hy
    have := Int.le_ceil (κ - 130900)
    exact ⟨Int.ceil_le.2 (by linarith), Int.cast_le (R := ℝ).1 (by push_cast; linarith)⟩⟩
  obtain ⟨e, small, he⟩ : ∃ e : ℤ, e.natAbs ≤ 4190208 ∧ (e : Fq) = a - y₀ - 523776 * (w.val : Fq) :=
    ⟨_, ZMod.natAbs_valMinAbs_le _, ZMod.coe_valMinAbs _⟩
  have at' (y : ℤ) : a - y = 523776 * (w.val : Fq) + (e + y₀ - y : ℤ) := by push_cast; rw [he]; ring
  refine ⟨e + y₀ - if e < -261932 then -523776 else if e < 130900 then -261888 else if e < 523732 then 261888 else 523776,
    fun y y' h h' side => ?_⟩
  have := near y h
  have := near y' h'
  dsimp only
  rw [at', at', markOf_eq, markOf_eq]
  · refine Prod.ext (decide_eq_decide.2 ?_) (propext ?_) <;> simp only [abs_lt, lt_abs] <;> split_ifs at side <;> omega
  all_goals simp only [abs_lt, lt_abs, abs_le]; split_ifs at side <;> omega

/-! ## Combine on a coset -/
theorem takes_iff {Γ : Setting} {k : Public} {d : Deal Γ.ρ} (key : k.2 = image k.1.2 d.secret) (p : Pick) (y : Pair) :
    Takes k d p y.1 ↔ size (centred (modq (p.offset + y.1 + scale p.c d.secret.1))) < 524288 - 120 ∧
      Hinted p.high (k.1.2.app (modq p.offset) + image k.1.2 y + modq (scale p.c (low k.2 - d.secret.2) - y.2)) := by
  have z : modq p.offset + (modq y.1 + scale p.c (modq d.secret.1)) - scale p.c (modq (0 : Pair).1) =
      modq (p.offset + y.1 + scale p.c d.secret.1) := by
    rw [Prod.fst_zero, modq_zero, scale_zero, sub_zero, modq_add, modq_add, modq_scale, add_assoc]
  have r : k.1.2.app (modq (p.offset + y.1 + scale p.c d.secret.1)) - scale p.c (scaleUp (high k.2)) =
      k.1.2.app (modq p.offset) + image k.1.2 y + modq (scale p.c (low k.2 - d.secret.2) - y.2) := by
    rw [modq_sub, modq_scale, modq_sub, ← sub_scaleUp_high, modq_add, modq_add, modq_scale, app_add, app_add, app_scale, scale_sub,
      scale_sub]
    nth_rw 2 [key]
    simp only [image, scale_add]
    abel
  simp only [Takes, combine, z, r]
  exact ⟨fun h => by_contra fun c => h (if_neg c), fun h => by rw [if_pos (by exact h)]; exact Option.some_ne_none _⟩
theorem takes {Γ : Setting} {k : Public} {d : Deal Γ.ρ} (key : k.2 = image k.1.2 d.secret) (p : Pick) (y : Pair)
    (hint : Hinted p.high (k.1.2.app (modq p.offset) + image k.1.2 y + modq (scale p.c (low k.2 - d.secret.2) - y.2)))
    (short : ∀ j, ¬ 524288 - 120 ≤ |(p.offset + y.1 + scale p.c d.secret.1) j|) : Takes k d p y.1 := by
  refine (takes_iff key p y).2 ⟨(size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun j => ?_), hint⟩
  have := short j
  rw [Int.abs_eq_natAbs] at this
  omega

/-! ## The widths and the centre of the sum -/
theorem rows_width : ∀ ρ ∈ rows, 105000 ≤ ρ.dev₁ ∧ 12 * 17980 ^ 2 + ρ.T' * 4092 ^ 2 ≤ 12 * ρ.dev₂ ^ 2 ∧
    12 * ρ.dev₂ ^ 2 ≤ 12 * 23250 ^ 2 + ρ.T' * 4092 ^ 2 ∧ ρ.T' ≤ 25 := by decide +kernel
theorem widths {ρ : Row} (h : ρ ∈ rows) : 105000 ≤ √ρ.T' * ρ.dev.1 ∧ 17980 ≤ √ρ.T' * ρ.dev.2 ∧ √ρ.T' * ρ.dev.2 ≤ 23250 := by
  obtain ⟨a, b, c, -⟩ := rows_width ρ h
  have T : (0 : ℝ) < ρ.T' := Nat.cast_pos.2 (rowFacts h).t.1
  have a : (105000 : ℝ) ≤ ρ.dev₁ := by exact_mod_cast a
  have b : (12 * 17980 ^ 2 + ρ.T' * 4092 ^ 2 : ℝ) ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast b
  have c : (12 * ρ.dev₂ ^ 2 : ℝ) ≤ 12 * 23250 ^ 2 + ρ.T' * 4092 ^ 2 := by exact_mod_cast c
  have e : (ρ.T' : ℝ) * ((12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / (12 * ρ.T')) = (12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / 12 := by field_simp
  simp only [Row.dev, ← sqrt_mul T.le, e, mul_div_cancel₀ _ T.ne']
  exact ⟨le_sqrt_of_sq_le (by gcongr), le_sqrt_of_sq_le (by linarith), sqrt_le_iff.2 ⟨by norm_num, by linarith⟩⟩
theorem centre {ι : Type} (S : Finset ι) (c : Chal) (D : ℝ) (x : ι → Pair) :
    ∑ i : S, -shifted c (D • real (x i)) = -shifted c (D • real (∑ i ∈ S, x i)) := by
  rw [sum_coe_sort S fun i => -shifted c (D • real (x i))]
  refine (map_sum (AddMonoidHom.mk' (fun x : Pair => -shifted c (D • real x)) fun a b => ?_) x S).symm
  simp only [real_add, smul_add, shifted, Prod.fst_add, Prod.snd_add, scale_add, ← neg_add, Prod.mk_add_mk]
theorem factor {n : ℕ} (h : n ≤ 25) : ENNReal.ofReal (smoothFactor (2⁻¹ ^ 110)) ^ n ≤ .ofReal (1 + 0.00005) := by
  have a : 0 ≤ smoothFactor (2⁻¹ ^ 110) ∧ smoothFactor (2⁻¹ ^ 110) ≤ 1.000001 := by
    unfold smoothFactor
    exact ⟨by norm_num, by norm_num⟩
  rw [← ENNReal.ofReal_pow a.1]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ a.1 a.2 _).trans ((pow_le_pow_right₀ (by norm_num) h).trans (by norm_num)))
/-- From the mass on a coset to the mean given the coset. -/
theorem le_given {α : Type} (p : PMF α) (test : α → Prop) (G : α → ℝ≥0∞) {U F a b : ℝ≥0∞} (U0 : U ≠ 0) (U1 : U ≠ ⊤) (G1 : ∀ x, G x ≤ 1)
    (mass : mean p (fun x => ind (test x)) ≤ (1 + a) * U) (h : U * F ≤ mean p (fun x => ind (test x) * G x) + U * b) :
    F ≤ mean (given p test) G + (a + b) := by
  have e : mean p (fun x => ind (test x) * G x) = mean p (fun x => ind (test x)) * mean (given p test) G := by
    rw [mean_ind, mul_mean_given]
    exact congrArg _ (funext fun x => by rw [mul_comm, mul_ind])
  refine (ENNReal.mul_le_mul_iff_right U0 U1).1 (h.trans ?_)
  have := mean_le_one (given p test) G1
  calc _ ≤ (1 + a) * U * mean (given p test) G + U * b := by rw [e]; gcongr
    _ = U * (mean (given p test) G + (a * mean (given p test) G + b)) := by ring
    _ ≤ U * (mean (given p test) G + (a * 1 + b)) := by gcongr
    _ = _ := by rw [mul_one]
end Accepting
open Accepting

/-- An event on the marks of the hints and on long coefficients, from independent coefficients to released nonces. -/
theorem released_ge (split : Split) {Γ : Setting} {S : Finset (Party Γ.ρ)} {k} {d : Deal Γ.ρ} (w : S → Common.Vec 8 Fq) (p : Pick) (good : Good S k d)
    (pinned : Pinned k.1.2) (fit : Fit p.c) (a : Common.Vec 8 Fq) (E : (Fin (8 * 256) → Bool × Prop) → Prop) (L : Fin (7 * 256) → ℤ → Prop)
    (G : Common.Vec 7 ℤ → Prop) (hG : ∀ y : Pair, image k.1.2 y = ∑ i, w i → (E fun i => markOf (p.high i) (a i - y.2 i)) → (∀ j, ¬ L j (y.1 j)) → G y.1) :
    let n := around (Proof.widened (Γ.row #S).T' (Γ.row #S).dev) (-shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i)))
    mean n (fun y => ind (E fun i => markOf (p.high i) (a i - y.2 i))) * (1 - ∑ j, mean n fun y => ind (L j (y.1 j))) ≤
      mean (released S k d w p.c) (fun y => ind (G (∑ i, (parts (y i)).1))) + .ofReal 0.0031 := by
  obtain ⟨w1, w2, w3⟩ := widths good.row
  obtain ⟨d1, d2⟩ := (rowFacts good.row).dev
  have T := (rows_width _ good.row).2.2.2
  have T0 := (rowFacts good.row).t.1
  have card : Fintype.card S = (Γ.row #S).T' := (Fintype.card_coe S).trans good.size
  have : Nonempty S := Fintype.card_pos_iff.1 (by omega)
  have ev := even good.row good.even
  set u := -shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i)) with hu
  set t := ∑ i, w i with ht
  have h := split k.1.2 pinned (Proof.widened (Γ.row #S).T' (Γ.row #S).dev) u t _ (fun i y => markOf (p.high i) (a i - y)) E L w1 w2 w3 fun i => cut ..
  have mass := (Proof.image_band (by positivity) (by norm_num) (by linarith) (by linarith) ev T0 u t).2
  have U : Common.unif _ t = ((q : ℝ≥0∞) ^ 2048)⁻¹ := by
    rw [Smoothing.unif_vec, ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num [q]) _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [← U, ← mean_ind_eq, mean_map] at mass
  have one := le_given _ _ (fun y : Pair => ind (G y.1)) (a := .ofReal 0.00005)
    (by rw [unif_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (PMF.apply_ne_top _ _)
    (fun _ => ind_le_one _) (mass.trans (mul_le_mul_left (by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      simpa only [pow_one] using factor (n := 1) (by norm_num)) _))
    (h.trans (add_le_add_left (mean_mono _ fun y _ => by
      rw [← ind_and, ← ind_and]
      exact ind_mono fun e => ⟨e.1, hG y e.1 e.2.1 e.2.2⟩) _))
  have sum := (Proof.coset_sum (by positivity) (by norm_num) (by linarith) (by linarith) ev
    (fun i : S => -shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (Γ.Δ.rest d S i))) w).mono (factor (card ▸ T))
  rw [card, centre, ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one] at sum
  have two := (mean_le_add_excess _ _ fun y : Pair => ind_le_one (G y.1)).trans
    (add_le_add le_rfl ((excess_comm ..).trans_le sum.excess_le_sub))
  have law : (released S k d w p.c).map (fun y i => parts (y i)) = indep fun i : S =>
      given (around (Γ.row #S).dev (-shifted p.c ((Γ.ρ.D : ℝ)⁻¹ • real (Γ.Δ.rest d S i)))) (image k.1.2 · = w i) := by
    rw [released, PMF.ext (indep_apply _) (q := pi _), PMF.ext (indep_apply _) (q := pi _), ← pi_map]
    refine congrArg pi (funext fun i => ?_)
    have e := cosetPairs _ k.1.2 _ _ _ (w i) (by linarith) (by linarith) (signer good.row good.even (good.check i i.2).2 fit).cov
    rw [parts_shift] at e
    exact e
  rw [← law, mean_map, mean_map] at two
  simp only [Prod.fst_sum] at two
  refine one.trans ((add_le_add_left two _).trans (le_of_eq ?_))
  rw [add_assoc, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
theorem residue_eq (a b : Common.Vec 8 Fq) (v : Common.Vec 8 ℤ) (y : Pair) : a + b + modq (v - y.2) = fun i => (a + b + modq v) i - y.2 i := by
  rw [modq_sub, ← add_sub_assoc]; rfl

theorem accepts_of (split : Split) : Accepts := by
  intro Γ S k d w p good pinned fit
  refine le_trans (le_of_eq ?_) (released_ge split w p good pinned fit
    (k.1.2.app (modq p.offset) + ∑ i, w i + modq (scale p.c (low k.2 - d.secret.2)))
    (fun m => (∀ i, (m i).2) ∧ Common.weight (fun i => (m i).1) ≤ 75) (fun j y => 524288 - 120 ≤ |p.offset j + y + scale p.c d.secret.1 j|) _
    fun y e h s => takes good.key p y (by rw [e, residue_eq, hinted_iff]; exact h) s)
  rw [formatAt, ← mean_sum]
  refine congrArg₂ (· * ·) (congrArg _ (funext fun y => by rw [residue_eq, hinted_iff])) (congrArg (1 - ·) (congrArg _ (funext fun y => ?_)))
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← mul_ind, one_mul]; rfl

end Glaze.Game.Signing
