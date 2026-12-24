import Glaze.Counted.Proof.Ripple.Moments
import Glaze.Counted.Proof.Ripple.Moment
-- Parts of `Glaze.Joined.Proof.Ripple` that read the table, copied for the rows 171 to 178.
/-! # One release on the rows 171 to 178 -/
noncomputable section
namespace Glaze.Game.Joined.Rip.Few
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
attribute [local irreducible] images
variable {L : Line} {ι : Type} [Fintype ι] {A : Mat} {P : ι → Signs}

section
variable {ν : ι → Coef → Measure ℝ} {F E : ι → ℝ → Coef → ℝ} (W : ∀ i, Wave L A (P i) (ν i) (F i) (E i))
include W
theorem moment_two (h : L ∈ lines) (hn : L.fewest ≤ Fintype.card ι) (w : ι → Common.Vec 6 Fq) :
    mean (indep fun i => onCoset (images A) (P i) (w i)) (fun y => .ofReal (rippleAt L F E y ^ 2)) ≤ .ofReal es ^ Fintype.card ι * .ofReal (((marks L).1 / 2 ^ 60 : ℝ) ^ 2) := by
  let x (k : ℕ) (φ : ℝ) : ℝ := (if k < 128 then front L φ else 1) * exp (-expo L 2 φ)
  have f0 (φ) : 0 < front L φ := by
    have o := (lineFacts h).omega; have : 0 ≤ bee L φ * (2 * omega L - omega L ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith [o.1, o.2])
    unfold front; positivity
  have x0 (k φ) : 0 < x k φ := mul_pos (by split_ifs; exacts [f0 φ, one_pos]) (exp_pos _)
  have x1 (k φ) : x k φ ≤ 1 := mul_le_one₀ (by split_ifs; exacts [(front_mem h φ).2, le_rfl]) (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (expo_nonneg h le_rfl φ)))
  have G0 (k i y) : 0 ≤ (if k < 128 then F else E) i (tone k) y := by split_ifs; exacts [((W i).le _ _ _ (tone_mem k).1 le_rfl).1, E_nonneg W i (tone_mem k).1 y]
  have T : ∑ k ∈ range 129, share L k * x k (tone k) ^ L.fewest ≤ (marks L).1 / 2 ^ 60 := by
    rw [sum_share fun k φ => x k φ ^ L.fewest]
    refine le_of_eq_of_le ?_ (second h)
    simp only [x, if_neg (lt_irrefl 128), one_mul]
    exact congrArg (2 * · + _) (sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)])
  have T0 : 0 < ∑ k ∈ range 129, share L k * x k (tone k) ^ L.fewest :=
    sum_pos' (fun k _ => mul_nonneg (share_nonneg k) (pow_pos (x0 ..) _).le) ⟨128, by simp, mul_pos (by norm_num [share]) (pow_pos (x0 ..) _)⟩
  simp only [mean, indep_apply]
  refine (sum_moment _ _ 2 (fun k _ => share_nonneg k) (fun k _ => pow_pos (x0 k (tone k)) L.fewest) (fun k _ y => prod_nonneg fun i _ => G0 k i _) T0 fun k _ =>
    prod_moment _ (fun _ => 1) (G0 k) (x0 ..).le (x1 ..) hn fun i => ?_).trans ?_
  · rw [one_mul]
    simp only [x]
    split_ifs
    exacts [((W i).two _ _ (tone_mem k).1 (tone_mem k).2).1, by rw [one_mul]; exact ((W i).two _ _ (tone_mem k).1 (tone_mem k).2).2]
  · rw [prod_const_one, mul_one]; gcongr
/-- The set `ℬ` is rare under all weights whose moments of order 48 are small. -/
theorem rare_le (h : L ∈ lines) (hn : L.fewest ≤ Fintype.card ι) (p : ι → Coef → ℝ≥0∞) (c : ι → ℝ≥0∞)
    (hp : ∀ i φ, 0 ≤ φ → φ ≤ freq 128 → ∑' y, p i y * .ofReal (E i φ y ^ 48) ≤ c i * .ofReal (es * exp (-expo L (48 * (1 + L.t)) φ) ^ 48)) :
    ∑' y : ι → Coef, (∏ i, p i (y i)) * ind (2⁻¹ ^ 18 < rippleAt L E E y) ≤ (.ofReal es ^ Fintype.card ι * ∏ i, c i) * .ofReal (2⁻¹ ^ 196) := by
  let x (φ : ℝ) : ℝ := exp (-expo L (48 * (1 + L.t)) φ)
  have x1 (φ) : x φ ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (expo_nonneg h (by linarith [(lineFacts h).t.1]) φ))
  have T : ∑ k ∈ range 129, share L k * x (tone k) ^ L.fewest ≤ 0.933 / 2 ^ 22 := (sum_share fun _ φ => x φ ^ L.fewest).trans_le (high h)
  have T0 : 0 < ∑ k ∈ range 129, share L k * x (tone k) ^ L.fewest :=
    sum_pos' (fun k _ => mul_nonneg (share_nonneg k) (by positivity)) ⟨128, by simp, mul_pos (by norm_num [share]) (by positivity)⟩
  have m := sum_moment (fun y : ι → Coef => ∏ i, p i (y i)) _ (G := fun k y => ∏ i, E i (tone k) (y i)) 48 (fun k _ => share_nonneg k) (fun k _ => pow_pos (exp_pos _) L.fewest)
    (fun k _ y => prod_nonneg fun i _ => E_nonneg W i (tone_mem k).1 _) T0 fun k _ =>
      prod_moment p c (fun i => E_nonneg W i (tone_mem k).1) (exp_pos _).le (x1 _) hn fun i => hp i _ (tone_mem k).1 (tone_mem k).2
  refine le_trans ?_ ((mul_le_mul_right m (.ofReal ((2 ^ 18) ^ 48))).trans ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    by_cases c : 2⁻¹ ^ 18 < rippleAt L E E y
    · rw [ind_pos c]
      simp only [rippleAt, ite_self] at c
      refine ENNReal.one_le_ofReal.2 (le_trans (by rw [← mul_pow]; norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c.le 48) (by positivity)))
    · rw [ind_neg c]; exact zero_le
  · rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le T 48) (by positivity)).trans ?_)) _
    rw [← mul_pow, show (2⁻¹ : ℝ) ^ 196 = (2⁻¹ ^ 4) ^ 48 * 2⁻¹ ^ 4 by rw [← pow_mul, ← pow_add], show (2 ^ 18 * (0.933 / 2 ^ 22) : ℝ) = 2⁻¹ ^ 4 * 0.933 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
end
/-- **Lemma 5 (c)**, on coefficients. -/
theorem release_mass (h : L ∈ lines) (s : ∀ i, Signer L A (P i)) (hn : L.fewest ≤ Fintype.card ι) (hm : Fintype.card ι ≤ L.m) {α : ℝ} (hα : 2 ≤ α ∧ α ≤ 2 ^ 14) :
    ∃ (Ξ : (ι → Coef) → ℤ → ℝ≥0∞) (B : (ι → Coef) → Prop),
    (∀ (w : ι → Common.Vec 6 Fq) v, mean (indep fun i => onCoset (images A) (P i) (w i)) (Ξ · v ^ α) ≤ .ofReal (exp (α * Counted.price α (eps L) (2⁻¹ ^ 18) (2⁻¹ ^ 195) 8 L.m))) ∧
    (∀ y v, ¬ B y → terms L Set.univ (sumMass fun i => massOf L.t A (P i) (spherical shells) (y i)) v ≤
      .ofReal es ^ Fintype.card ι * (∏ i, inside (image A (parts (y i)))) * terms L Set.univ (sumMass fun _ : ι => freeMass L (chiLaw 257)) v *
        (∏ i, onCoset (images A) (P i) (image A (parts (y i))) (y i)) * Ξ y v) ∧
    ∀ w : ι → Common.Vec 6 Fq, ∑' y : ι → Coef, (∏ i, nonceMass L.t A (P i) (spherical shells) (y i)) * ind (B y ∧ ∀ i, image A (parts (y i)) = w i) ≤
      (.ofReal es ^ Fintype.card ι * ∏ i, inside (w i)) * .ofReal (2⁻¹ ^ 195) := by
  obtain ⟨-, -, f1, m9⟩ := (lineFacts h).size
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have m7 : L.m ≤ 128 := by omega
  have h128 := hm.trans m7
  choose ν F E W H using fun i => exists_wave h (s i)
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  set τ : ℝ := 2 ^ (-67.9 : ℝ) with hτ
  have τ0 : 0 ≤ τ := by positivity
  let u (y : ι → Coef) (i : ι) := massOf L.t A (P i) (spherical (chiLaw 257)) (y i)
  let x (y : ι → Coef) (i : ι) := massOf L.t A (P i) (spherical extra) (y i)
  let B (y : ι → Coef) : Prop := 2⁻¹ ^ 18 < rippleAt L E E y
  have xu (y i n) : x y i n ≤ .ofReal τ * u y i n := massOf_le extra_le _ _
  have coset (ν : Measure ℝ) [SFinite ν] (i t n) : (∑' y, if image A (parts y) = t then massOf L.t A (P i) (spherical ν) y n else 0) ≤ (.ofReal es * inside t) * freeMass L ν n := by
    rw [mul_assoc]; exact (massOf_coset h (s i) ν t n).1
  have pw : (1 + ENNReal.ofReal τ) ^ Fintype.card ι = .ofReal ((1 + τ) ^ Fintype.card ι) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one τ0, ENNReal.ofReal_one]
  have n' : (Fintype.card ι : ℝ) ≤ L.m := by exact_mod_cast hm
  have m' : (L.m : ℝ) ≤ 128 := by exact_mod_cast m7
  have small := pow_le_small τ0 tau_le h128
  have b1 : (1 + τ) ^ Fintype.card ι ≤ 1.001 := small.trans (by
    have : 1.001 * (Fintype.card ι : ℝ) * τ ≤ 1.001 * 128 * 2⁻¹ ^ 60 := by have := tau_le; gcongr; linarith
    norm_num at this ⊢; linarith)
  have e0 : 0 ≤ es := by unfold es smoothFactor; norm_num
  have key (w : ι → Common.Vec 6 Fq) (v : ℤ) (good : ∀ i, Inside (w i)) : ∃ Ξ : (ι → Coef) → ℝ≥0∞,
      mean (indep fun i => onCoset (images A) (P i) (w i)) (Ξ · ^ α) ≤ .ofReal (exp (α * Counted.price α (eps L) (2⁻¹ ^ 18) (2⁻¹ ^ 195) 8 L.m)) ∧
      ∀ y, ¬ B y → onImages A w (fun y => terms L Set.univ (sumMass fun i n => u y i n + x y i n) v) y ≤
        (∑' z, onImages A w (fun y => terms L Set.univ (sumMass (u y)) v) z) * indep (fun i => onCoset (images A) (P i) (w i)) y * Ξ y := by
    obtain ⟨K, K1, K2⟩ := uncut_near W s h128 w good v
    have G := size_pos' A
    have u0 := Grid.unit_mem.1
    choose e e1 e2 e3 using K2
    have off (y) (hy : ¬ B y) : |e y| ≤ 2⁻¹ ^ 18 := (e2 y).trans ((rippleAt_le W y).trans (not_lt.1 hy))
    obtain ⟨p1, p2⟩ := eps_mem h
    refine (Counted.weighs _ _ _ _ (fun y => (1 + .ofReal τ) ^ Fintype.card ι * ∑ i, onImages A w (fun y => terms L Set.univ (sumMass (Function.update (u y) i (x y i))) v) y) e K α (eps L) _ (2⁻¹ ^ 80) _ 8 L.m
      (lt_of_lt_of_le (by positivity) K1) hα.1 hα.2 (lt_of_lt_of_le (by positivity) p1) p2 (by norm_num) (by positivity) (by norm_num at p1 ⊢; linarith) (by positivity) (by norm_num) m7
      (fun y => ⟨e1 y, e3 y⟩) ?_ ((mean_mono _ fun y _ => ind_mono fun c => by_contra fun n => c.not_ge (off y n)).trans ?_) (fun y => ⟨?_, ?_⟩) ?_).imp fun Ξ a => ⟨a.1, fun y hy => a.2 y (off y hy)⟩
    · refine (mean_mono _ fun y _ => ENNReal.ofReal_le_ofReal (sq_abs (e y) ▸ pow_le_pow_left₀ (abs_nonneg _) (e2 y) 2)).trans ((moment_two W h hn w).trans ((mul_le_mul_left (es_pow h128) _).trans ?_))
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (eps_sq h)
    · simp only [mean, indep_apply]
      refine (rare_le W h hn _ (fun _ => 1) fun i φ h0 h1 => ((H i φ (w i) h0 h1).1).trans_eq (one_mul _).symm).trans ?_
      rw [prod_const_one, mul_one]
      refine (mul_le_mul_left (es_pow h128) _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · unfold onImages; split_ifs
      · refine (terms_le (fun n => sumMass_le (c := fun _ => 1 + .ofReal τ) (g := u y) (fun i n => ?_) n) v).trans (mul_le_mul_left ?_ _)
        · rw [add_mul, one_mul]; exact add_le_add_right (xu y i n) _
        · rw [prod_const, card_univ, pw]
          refine ENNReal.ofReal_le_ofReal (small.trans ?_)
          have := tau_step
          calc 1 + 1.001 * Fintype.card ι * τ = 1 + Fintype.card ι * (1.001 * τ) := by ring
            _ ≤ _ := by gcongr
      · exact zero_le
    · unfold onImages; split_ifs
      · refine (terms_le (k := 1) (fun n => (sumMass_add_le (xu y) n).trans_eq (one_mul _).symm) v).trans_eq ?_
        rw [one_mul, terms_add, terms_mul]
        congr 2
        simp only [← tsum_fintype (L := .unconditional ι)]
        exact terms_tsum ..
      · exact zero_le
    · rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      have one (i : ι) : ∑' y, onImages A w (fun y => terms L Set.univ (sumMass (Function.update (u y) i (x y i))) v) y ≤
          .ofReal ((es * (Prem.kept A)⁻¹) ^ Fintype.card ι * (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit))))) := by
        have := tsum_onImages L (A := A) w (fun j y => massOf L.t A (P j) (spherical (if j = i then extra else chiLaw 257)) y)
          (g := Function.update (fun _ : ι => freeMass L (chiLaw 257)) i (freeMass L extra))
          (c := fun j => .ofReal es * inside (w j)) (fun j n => by
            by_cases e : j = i
            · subst e; simp only [if_true, Function.update_self]; exact coset extra j _ n
            · simp only [if_neg e, Function.update_of_ne e]; exact coset _ j _ n) Set.univ v
        refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (this.trans ?_)
        · congr 1; funext y; congr 2; funext j
          by_cases e : j = i
          · subst e; simp only [if_true, Function.update_self, x]
          · simp only [if_neg e, Function.update_of_ne e, u]
        · simp only [inside_good A (good _), ← ENNReal.ofReal_mul e0]
          rw [prod_const, card_univ, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (extra_terms h h128 i v) _
      refine (mul_le_mul_right (sum_le_sum fun i _ => one i) _).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul, pw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right K1 (by positivity)))
      have b2 : es ^ Fintype.card ι ≤ 1.001 := by
        have := es_pow h128
        rwa [← ENNReal.ofReal_pow e0, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
      rw [mul_pow]
      calc _ ≤ 1.001 * (L.m * (1.001 * (Prem.kept A)⁻¹ ^ Fintype.card ι * (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit)))))) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ (Prem.kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) * (L.m * 2⁻¹ ^ 77) := by positivity
          nlinarith
  choose Ξ Ξ1 Ξ2 using key
  refine ⟨fun y v => if g : ∀ i, Inside (image A (parts (y i))) then Ξ _ v g y else 0, B, fun w v => ?_, fun y v hy => ?_, fun w => ?_⟩
  · have on (y) (hy : y ∈ (indep fun i => onCoset (images A) (P i) (w i)).support) : (fun i => image A (parts (y i))) = w := by
      funext i
      obtain ⟨N, -, -, N3⟩ := (Proof.cosetMass _ _ _ (images A) _ (P i) η1 (s i).honest).2 (w i)
      by_contra c
      exact hy (by rw [indep_apply]; exact prod_eq_zero (mem_univ i) ((N3 _).trans (if_neg (by rwa [images_image]))))
    by_cases g : ∀ i, Inside (w i)
    · refine le_trans (le_of_eq (mean_congr _ fun y hy => ?_)) (Ξ1 w v g)
      obtain rfl := on y hy
      simp only [dif_pos g]
    · refine mean_le _ fun y hy => ?_
      obtain rfl := on y hy
      simp only [dif_neg g]
      rw [ENNReal.zero_rpow_of_pos (by linarith [hα.1])]; exact zero_le
  · by_cases g : ∀ i, Inside (image A (parts (y i)))
    · have := Ξ2 _ v g y hy
      rw [onImages, if_pos fun _ => rfl, indep_apply] at this
      simp only [dif_pos g]
      refine ((terms_le (k := 1) (fun n => (sumMass_le (c := fun _ => 1) (fun i n => (massOf_shells (y i) n).trans_eq
        (one_mul _).symm) n).trans_eq (by rw [prod_const_one])) v).trans_eq (one_mul _)).trans (this.trans ?_)
      gcongr
      refine (tsum_onImages L _ (fun i y => massOf L.t A (P i) (spherical (chiLaw 257)) y) (fun i n => coset _ i _ n) _ v).trans_eq ?_
      rw [prod_mul_distrib, prod_const, card_univ]
    · obtain ⟨i, hi⟩ := not_forall.1 g
      rw [terms_zero L (i := i) (massOf_zero (s i) _ hi)]; exact zero_le
  · have cut (i y) : nonceMass L.t A (P i) (spherical shells) y ≤ (1 + .ofReal τ) * nonceMass L.t A (P i) (spherical (chiLaw 257)) y := by
      rw [← tsum_massOf (s i), ← tsum_massOf (s i), ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun n => (massOf_shells y n).trans (by rw [add_mul, one_mul]; exact add_le_add_right (massOf_le extra_le _ _) _)
    have r := rare_le W h hn (fun i y => if image A (parts y) = w i then nonceMass L.t A (P i) (spherical (chiLaw 257)) y else 0) (fun i => inside (w i))
      fun i φ h0 h1 => by simpa only [ite_mul, zero_mul, Nat.cast_ofNat] using (H i φ (w i) h0 h1).2
    refine le_trans ?_ ((mul_le_mul_right r ((1 + .ofReal τ) ^ Fintype.card ι)).trans ?_)
    · rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun y => ?_
      by_cases on : ∀ i, image A (parts (y i)) = w i
      · simp only [on, if_true, implies_true, and_true, ← mul_assoc]
        exact mul_le_mul_left ((prod_le_prod' fun i _ => cut i (y i)).trans_eq (by rw [prod_mul_distrib, prod_const, card_univ])) _
      · rw [ind_neg fun c => on c.2, mul_zero]; exact zero_le
    · rw [mul_left_comm, pw, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right b1 (by positivity)).trans (by norm_num))) _
theorem eps_eq : ∀ z ∈ Counted.table, z.wide → z.line ∈ lines ∧ z.line.fewest = 1 ∧ (marks z.line).2 = 10 * z.printed.ε - (if z.size.number = 178 then 1 else 0) ∧
    z.extra.comb ≠ 128 ∧ min z.key.T z.key.m = z.line.m := by decide +kernel
theorem rippled : Counted.Rippled := by
  intro z hz wide L R ι _ A x κ w c α e p hn hm f a1 a2 Q flat
  obtain ⟨h, q1, q2, q3, q4⟩ := eps_eq z hz wide
  rw [Counted.Record.price, if_neg q3, q4, Counted.Record.ε, ← q2]
  replace hn : L.fewest ≤ Fintype.card ι := q1 ▸ hn
  replace h : L ∈ lines := h
  have s (i) := signer h e (p i) f
  obtain ⟨Ξ, B, h1, h2, h3⟩ := release_mass h s hn hm ⟨a1, a2⟩
  have q (u) (y : ι → Coef) : Q u (fun i => parts (y i)) = ∏ i, onCoset (images A) (partyAt L (x i) (κ i) c) (u i) (y i) :=
    (indep_apply ..).trans (prod_congr rfl fun i _ => coset_apply h (u i) (y i))
  have back (y : ι → Coef) : (fun i => (partsEquiv ℤ).symm (parts (y i))) = y := funext fun i => (partsEquiv ℤ).symm_apply_apply (y i)
  refine ⟨fun y v => Ξ (fun i => (partsEquiv ℤ).symm (y i)) v, fun y => B fun i => (partsEquiv ℤ).symm (y i), fun u v => le_trans (le_of_eq ?_) (h1 u v),
    fun y v hy => ?_, fun u => le_trans (le_of_eq ?_) (h3 u)⟩
  · unfold mean
    rw [tsum_pairs]
    exact tsum_congr fun y => by rw [q, indep_apply]; simp only [back]
  · obtain ⟨y, rfl⟩ := (Equiv.piCongrRight fun _ : ι => partsEquiv ℤ).surjective y
    have hy' : ¬ B y := back y ▸ hy
    show jointly L A x κ w c (fun i => parts (y i), v, true) ≤ flat (fun i => image A (parts (y i))) * terms L Set.univ (uncut L (Fintype.card ι)) v *
      Q _ (fun i => parts (y i)) * Ξ (fun i => (partsEquiv ℤ).symm (parts (y i))) v
    rw [q, back, uncut_eq]
    refine le_trans ((joint_apply ..).trans ?_).le ((terms_subset L (Set.subset_univ (Set.Ico (0 : ℤ) L.chain)) _ v).trans (h2 y v hy'))
    simp only [attempt_apply (s _)]
    exact coin_terms ..
  · simp only [jointly, mean_bind', mean_pure', mean_const]
    rw [mean, tsum_pi_prod, tsum_pairs]
    refine tsum_congr fun y => ?_
    simp only [indep_apply, ENNReal.tsum_mul_right, back, attempt_apply (s _)]
    rw [Subgaussian.tsum_pi (B := fun _ => ℤ) fun i n => massOf L.t A (partyAt L (x i) (κ i) c) (spherical shells) (y i) n]
    simp only [tsum_massOf (s _)]

end Glaze.Game.Joined.Rip.Few
