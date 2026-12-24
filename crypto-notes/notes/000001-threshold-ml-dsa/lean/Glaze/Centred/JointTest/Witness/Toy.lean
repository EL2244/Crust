import Common.Tools.GaussReject
import Common.Tools.Norm
import Glaze.Centred.JointTest.Witness.ToyTools
import Glaze.Centred.JointTest.Witness.Nonce
-- A copy of `JointTest.Witness.Toy` for lists of rows, files and three widths.
/-! # The premises of the game can be met, and the test is needed

Two signers each hold half of a key of ML-DSA-65. In the toy each signer keeps its nonce by Gaussian rejection, and the attempt
passes if both keep. It meets the premises with the moment one. In the control each signer always keeps its nonce. Then a release
shows the shift of the key, and its moment grows with the order. -/
noncomputable section
namespace JointTest.Witness
open Common Common.KeyOnly Classical Real JointTest.Proof
open Finset hiding image
open scoped ENNReal

/-- The deviations of one signer's nonce on the two parts, and at each place, with 28,000 on the first polynomial of the second part. -/
def two : ℝ × ℝ := (80000, 14000)
def dev : RealPair := three two 28000
/-- A centred Gaussian pair, drawn again until its image has no coefficient `q - 1`. -/
def nonce (A : Mat) : PMF Pair := given (spread dev 0) fun y => Inside (image A y)
/-- Zero with the chance `a`, and one otherwise. -/
def vote (a : ℝ≥0∞) : PMF ℤ := (biased a).map fun b => if b then 0 else 1
/-- The two signers. -/
abbrev Both := ↥(univ : Finset (Fin 2))
/-- The sum of two votes. -/
def tally (p : ℝ≥0∞) : PMF ℤ := (indep fun _ : Both => vote p).map fun n => ∑ i, n i
/-- Half of the key. -/
def half (s : Pair) : RealPair := (1 / 2 : ℝ) • real s
/-- A signer with the shift `s` and the nonce `y` scores zero with the chance `keep s y`. The attempt passes if both score zero. -/
abbrev pairTest (p : ℝ≥0∞) (keep : RealPair → Pair → ℝ≥0∞) : Test where
  Known := Unit
  Open := Unit
  Team := Unit
  Member := Fin 2
  Twist := Unit
  Latent := Pair
  Entries := Unit
  Toss := Unit
  Proof := Unit
  seen _ := ()
  crew _ := univ
  rules _ := .centred 2 19799 (.read [])
  dev _ := two
  dev₀ _ := 28000
  rest _ s _ _ := half s
  off _ _ := 0
  draw _ k _ _ _ := (nonce k.1.2).map fun y => (y, y)
  score _ k _ _ y c := (vote (keep (shifted c (half k.2)) y)).map (·, false)
  coin _ := pure (0, true)
  toss _ := pure ()
  passes _ _ _ _ v _ := v = 0
  total _ := (tally p).map (·, true)
  tilted _ _ _ := (tally p).map ((), ·)
  top _ v := if v = 0 then p ^ 2 else ⊤
  safe _ _ _ _ v := v = 0
  watched _ := 0
  twist _ _ := ()
/-- Gaussian rejection: a nonce is kept with the chance `φ(y + s)/(32 φ(y))`, cut at one. The density `φ` is `densR` of `Proof/CosetMass`. -/
def toy : Test := pairTest 32⁻¹ fun s y => 32⁻¹ * .ofReal (densR dev (-s) y / densR dev 0 y)
/-- No test: each nonce is kept. -/
def control : Test := pairTest 1 fun _ _ => 1
/-- The matrix has even cosets, and the key has the range of the standard's keys. -/
def good (_ : Unit) (k : Key) : Prop := Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 k.1.2 ∧ size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4
/-- Two signers, a factor of `1 + 2⁻¹⁰⁰` for each, and no release outside the safe values. -/
def figures (α M : ℝ) : Figures := ⟨2, 1 + 1 / 2 ^ 100, 1, α, M, 0, 1 / 2 ^ 110⟩

/-- The toy meets the premises with `M = 1` at each order. A uniform matrix and a key of the standard are good but for `2⁻²¹⁹`, the
rests of a nonzero key are not zero, some challenge is admissible, and the ideal chance of a pass is `1/1024`. -/
def ToyMeets : Prop := (∀ α, 1 < α → toy.Meets good (figures α 1)) ∧ spoilt (Stock.key.map ((), ·)) good ≤ 1 / 2 ^ 219 ∧
  (∀ s ≠ 0, ∀ i, toy.rest () s () i ≠ 0) ∧ (∃ c, Fit c) ∧ toy.total () (0, true) = 1024⁻¹
/-- The control meets the premises only with a large moment. It does at `M = 2 exp(α(α - 1)/12)`. For any ideal masses, safe values and
tilted draw, with factors up to `1 + 2⁻⁴⁰`, a tail below one and an order `α ≥ 2`, it needs `M ≥ exp(α(α - 1)/200000)`. So `s` releases cost at least
`exp(s (α - 1)/200000)` in `Forges`. -/
def ControlFails : Prop := (∀ α, 1 < α → control.Meets good (figures α (2 * exp (α * (α - 1) / 12)))) ∧
  ∀ top safe tilted n, ({ control with top := top, safe := safe, tilted := tilted } : Test).Meets good n →
    n.k ≤ 1 + 1 / 2 ^ 40 → n.Z ≤ 1 + 1 / 2 ^ 40 → n.tail < 1 → 2 ≤ n.α → exp (n.α * (n.α - 1) / 200000) ≤ n.M

/-! ## One signer -/
/-- A bound on the smoothing factor. -/
def E : ℝ≥0∞ := .ofReal (1 + 1 / 2 ^ 108)
/-- The nonce on one coset, around `u`. -/
abbrev onCoset' (A : Mat) (u : RealPair) (w : Common.Vec 6 Fq) : PMF Pair := given (spread dev u) (image A · = w)
/-- The image of a nonce. -/
def shows (A : Mat) : PMF (Common.Vec 6 Fq) := given ((spread dev 0).map (image A)) Inside
theorem above_dev : Above 80000 14000 dev := above_three (σ := two) (by norm_num [two])
theorem d0 : Wide dev := above_dev.wide (by norm_num) (by norm_num)
theorem above_smooth : Above (√32 * 1183) 1183 dev := by
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  exact ⟨fun i => le_trans (by linarith) (above_dev.1 i), fun i => le_trans (by norm_num) (above_dev.2 i)⟩
section
variable {A : Mat} (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A)
include hA
theorem even_dev : Smoothing.Even (1 / 2 ^ 110) (two.1 / √2) (two.2 / √2) A := by
  have a : √2 ≤ 2 := sqrt_le_iff.2 (by norm_num)
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  refine hA.mono ?_ ?_ <;> rw [le_div_iff₀ (by positivity)] <;> simp only [two] <;> nlinarith [sqrt_nonneg 2, sqrt_nonneg 32]
theorem band (u w) : .ofReal ((1 - 1 / 2 ^ 110) / (q : ℝ) ^ 1536) ≤ mass A dev u w ∧
    mass A dev u w ≤ .ofReal ((1 + 1 / 2 ^ 110) / (q : ℝ) ^ 1536) :=
  mass_band (by norm_num) (by positivity) (by norm_num) hA above_smooth u w
theorem mass_ne (u w) : mass A dev u w ≠ 0 ∧ mass A dev u w ≠ ⊤ :=
  ⟨((ENNReal.ofReal_pos.2 (div_pos (by norm_num) (pow_pos (by norm_num [q]) _))).trans_le (band hA u w).1).ne',
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (band hA u w).2⟩
theorem mass_le (u v w) : mass A dev u w ≤ E * mass A dev v w := by
  refine (band hA u w).2.trans (le_trans ?_ (mul_le_mul_right (band hA v w).1 _))
  have K : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
  generalize (q : ℝ) ^ 1536 = k at K
  rw [E, ← ENNReal.ofReal_mul (by norm_num), ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) K.le)
theorem near (u v w) : mass A dev u w * (mass A dev v w)⁻¹ ≤ E ∧ 1 ≤ E * (mass A dev u w * (mass A dev v w)⁻¹) := by
  have c := ENNReal.mul_inv_cancel (mass_ne hA v w).1 (mass_ne hA v w).2
  constructor
  · calc _ ≤ E * mass A dev v w * (mass A dev v w)⁻¹ := by gcongr; exact mass_le hA u v w
      _ = _ := by rw [mul_assoc, c, mul_one]
  · rw [← c, ← mul_assoc]; gcongr; exact mass_le hA v u w
theorem shows_near : RatioLe (E ^ 2) (shows A) inside ∧ RatioLe (E ^ 2) inside (shows A) := by
  have s := Smoothing.even_smooths _ _ _ A (by positivity) (by norm_num) (by norm_num) hA dev 0 above_smooth.1 above_smooth.2
  have e : ENNReal.ofReal ((1 + 1 / 2 ^ 110) / (1 - 1 / 2 ^ 110)) ≤ E := ENNReal.ofReal_le_ofReal (by norm_num)
  dsimp only at s
  unfold shows inside spread
  rw [sq]
  exact ⟨(s.1.mono e).given (s.2.mono e) _, (s.2.mono e).given (s.1.mono e) _⟩
theorem coset_apply (u w y) : onCoset' A u w y = dens A dev u w y * (mass A dev u w)⁻¹ := given_spread d0 u w (mass_ne hA u w).1 y
omit hA in
theorem nonce_apply (y : Pair) : nonce A y = shows A (image A y) * onCoset' A 0 (image A y) y := split_given _ _ _ y
theorem mean_nonce (w) (g : Pair → ℝ≥0∞) : mean (nonce A) (fun y => ind (image A y = w) * g y) = shows A w * mean (onCoset' A 0 w) g := by
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  by_cases h : image A y = w
  · rw [ind_pos h, one_mul, nonce_apply, h, mul_assoc]
  · rw [ind_neg h, coset_apply hA, Proof.dens, if_neg h]; simp only [zero_mul, mul_zero]
/-- The ratio of the densities around two centres moves the draw on a coset from one to the other. -/
theorem coset_move (u v : RealPair) (y : Pair) : onCoset' A u (image A y) y * .ofReal (densR dev v y / densR dev u y) ≤
    E * onCoset' A v (image A y) y := by
  have c := ENNReal.mul_inv_cancel (mass_ne hA v (image A y)).1 (mass_ne hA v (image A y)).2
  rw [coset_apply hA, coset_apply hA, Proof.dens, Proof.dens, if_pos rfl, if_pos rfl, mul_right_comm, ← ENNReal.ofReal_mul (densR_pos d0 _ _).le,
    mul_div_cancel₀ _ (densR_pos d0 _ _).ne']
  calc _ = .ofReal (densR dev v y) * (mass A dev u (image A y))⁻¹ * (mass A dev v (image A y) * (mass A dev v (image A y))⁻¹) := by
        rw [c, mul_one]
    _ = mass A dev v (image A y) * (mass A dev u (image A y))⁻¹ * (.ofReal (densR dev v y) * (mass A dev v (image A y))⁻¹) := by ring
    _ ≤ _ := by gcongr; exact (near hA _ _ _).1
theorem coset_ne (u : RealPair) (y : Pair) : onCoset' A u (image A y) y ≠ 0 := by
  rw [coset_apply hA, Proof.dens, if_pos rfl]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (densR_pos d0 _ _)).ne' (ENNReal.inv_ne_zero.2 (mass_ne hA _ _).2)
end
theorem vote_apply (a : ℝ≥0∞) (n : ℤ) : vote a n = min a 1 * ind (0 = n) + (1 - min a 1) * ind (1 = n) := by
  rw [← mean_ind_eq, vote, mean_map, mean_biased]; rfl
theorem vote_zero (a : ℝ≥0∞) : vote a 0 = min a 1 := by simp [vote_apply, ind]
theorem vote_one (a : ℝ≥0∞) : vote a 1 = 1 - min a 1 := by simp [vote_apply, ind]
theorem vote_other (a : ℝ≥0∞) {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : vote a n = 0 := by simp [vote_apply, ind, h0.symm, h1.symm]
theorem votes_zero (c a : Both → ℝ≥0∞) :
    ∑' n : Both → ℤ, (∏ i, c i * vote (a i) (n i)) * ind (∑ i, n i = 0) = ∏ i, c i * min (a i) 1 := by
  rw [tsum_eq_single 0]
  · simp [vote_zero]
  · intro n hn
    by_cases h : ∀ i, 0 ≤ n i
    · rw [ind_neg fun e => hn (funext fun i => (sum_eq_zero_iff_of_nonneg fun i _ => h i).1 e i (mem_univ i)), mul_zero]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [prod_eq_zero (mem_univ i) (by rw [vote_other _ (by omega) (by omega), mul_zero]), zero_mul]
theorem tally_zero {p : ℝ≥0∞} (hp : p ≤ 1) : tally p 0 = p ^ 2 := by
  have := votes_zero 1 fun _ => p
  simp only [Pi.one_apply, one_mul, min_eq_left hp, prod_const, card_univ, Fintype.card_coe, Fintype.card_fin] at this
  rw [← mean_ind_eq, tally, mean_map, ← this, mean]
  simp only [indep_apply]
theorem short {c : Chal} (hc : Fit c) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) : len dev (shifted c (half s)) ≤ 0.078 := by
  have l : ∑ k, |c k| ≤ 49 := hc.1 ▸ sum_le_sum fun k _ => by rw [← sq_abs]; exact Int.le_self_sq _
  have b {n : ℕ} {v : Common.Vec n ℤ} (h : size v ≤ 4) {d : ℝ} (d0 : 0 < d) {D : Common.Vec n ℝ} (hD : ∀ i, d ≤ D i) :
      ∑ i, scale c ((1 / 2 : ℝ) • fun i => (v i : ℝ)) i ^ 2 / D i ^ 2 ≤ (n * 256 : ℕ) * (98 ^ 2 / d ^ 2) := by
    refine (sum_le_card_nsmul _ _ (98 ^ 2 / d ^ 2) fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a := (abs_scale_le c v 4 (size_le_iff_abs.1 h) i).trans (mul_le_mul_of_nonneg_right l (by norm_num))
    have a' : |((scale c v i : ℤ) : ℝ)| ≤ 49 * 4 := by exact_mod_cast a
    rw [scale_smul, Pi.smul_apply, ← cast_scale, smul_eq_mul]
    refine div_le_div₀ (by positivity) (sq_le_sq' ?_ ?_) (by positivity) (pow_le_pow_left₀ d0.le (hD i) 2) <;> linarith [abs_le.1 a']
  refine (add_le_add (b h1 (by norm_num) above_dev.1) (b h2 (by norm_num) above_dev.2)).trans ?_
  norm_num

/-! ## Two signers -/
variable {p : ℝ≥0∞} {keep : RealPair → Pair → ℝ≥0∞}
/-- The nonce and the score of one signer. -/
def scored (A : Mat) (g : Pair → ℝ≥0∞) : PMF (Pair × ℤ) := (nonce A).bind fun y => (vote (g y)).map (y, ·)
theorem scored_apply (A : Mat) (g : Pair → ℝ≥0∞) (y : Pair) (n : ℤ) : scored A g (y, n) = nonce A y * vote (g y) n := by
  rw [← mean_ind_eq, scored, mean_bind, mean, tsum_eq_single y]
  · rw [mean_map, ← mean_ind_eq (vote _)]; simp only [Prod.mk.injEq, true_and]
  · intro x hx
    rw [mean_map]; simp only [Prod.mk.injEq, hx, false_and, ind_false, mean_const, mul_zero]
theorem joint_eq (κ A : Unit) (k : Key) (tw) (c : Both → Chal) : (pairTest p keep).joint κ k A tw c =
    (indep fun i : Both => scored k.1.2 (keep (shifted (c i) (half k.2)))).map
      fun d => (fun i => (d i).1, (fun n : Both → ℤ => (∑ i, n i, true)) fun i => (d i).2) := by
  have e (i : Both) : (do let d ← (nonce k.1.2).map fun y => (y, y)
                          pure (d.2, (← (vote (keep (shifted (c i) (half k.2)) d.1)).map (·, false)).1) : PMF (Pair × ℤ)) =
      scored k.1.2 (keep (shifted (c i) (half k.2))) := ext_mean fun g => by
    simp only [scored, mean_bind', mean_bind, mean_map, mean_pure']
  refine ext_mean fun g => ?_
  simp only [← e, Test.joint, mean_bind', mean_map, mean_pure', zero_add]
theorem joint_zero (κ A : Unit) (k : Key) (tw) (c : Chal) (y : Both → Pair) :
    (pairTest p keep).joint κ k A tw (fun _ => c) (y, 0, true) =
    ∏ i, nonce k.1.2 (y i) * min (keep (shifted c (half k.2)) (y i)) 1 := by
  rw [joint_eq, map_pairs _ fun n : Both → ℤ => (∑ i, n i, true), ← votes_zero]
  simp only [scored_apply, Prod.mk.injEq, and_true]
theorem E_cube : E ^ 2 * E ≤ .ofReal (1 + 1 / 2 ^ 100) := by
  rw [E, ← pow_succ, ← ENNReal.ofReal_pow (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem one_le_E : 1 ≤ E := ENNReal.one_le_ofReal.2 (by norm_num)

theorem meets {α M : ℝ} {m : ℝ≥0∞} (hα : 1 < α) (hM : 1 ≤ M) (hm : m ^ 2 ≤ .ofReal M) (hp : p ≤ 1) (ξ : RealPair → Pair → ℝ≥0∞)
    (x0 : ∀ s y, ξ s y ≠ 0)
    (cover : ∀ s y, min (keep s y) 1 ≤ p * ξ s y * .ofReal (densR dev (-s) y / densR dev 0 y))
    (h : ∀ A, Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A → ∀ s, len dev s ≤ 0.078 → ∀ w,
      (∀ n, mean (onCoset' A 0 w) (fun y => vote (keep s y) n) ≤ E * vote p n) ∧ mean (onCoset' A (-s) w) (ξ s · ^ α) ≤ m) :
    (pairTest p keep).Meets good (figures α M) where
  ranges := by refine ⟨?_, le_rfl, hα, hM, le_rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [figures, pairTest, two]
  crews _ := ⟨univ_nonempty, le_rfl⟩
  sums _ k _ _ := by
    show ∑ _i : Fin 2, half k.2 = real k.2 + 0
    rw [Fin.sum_univ_two, half, ← add_smul, add_halves, one_smul, add_zero]
  even _ _ g _ := even_dev g.1
  flat _ k g _ _ _ _ w := by
    have e := mean_nonce g.1 w 1
    simp only [Pi.one_apply, mul_one] at e
    refine le_trans (le_of_eq ?_) (((shows_near g.1).1 w).trans (mul_le_mul_left ((le_mul_of_one_le_right' one_le_E).trans E_cube) _))
    rw [← mean_ind_eq, mean_map]
    show mean ((nonce k.1.2).map fun y => (y, y)) _ = _
    rw [mean_map, e, show (1 : Pair → ℝ≥0∞) = fun _ => 1 from rfl, mean_const, mul_one]
  shown _ k g A tw c hc w v := by
    have one (i : Both) (n : ℤ) : (scored k.1.2 (keep (shifted (c i) (half k.2)))).map (fun d => (image k.1.2 d.1, d.2)) (w i, n) ≤
        .ofReal (1 + 1 / 2 ^ 100) * inside (w i) * vote p n := by
      rw [← mean_ind_eq, mean_map, scored, mean_bind]
      simp only [mean_map, Prod.mk.injEq, ind_and, mean_mul, mean_ind_eq]
      rw [mean_nonce g.1]
      calc _ ≤ E ^ 2 * inside (w i) * (E * vote p n) :=
            mul_le_mul' ((shows_near g.1).1 _) ((h _ g.1 _ (short (hc i) g.2.1 g.2.2) _).1 n)
        _ = E ^ 2 * E * inside (w i) * vote p n := by ring
        _ ≤ _ := by gcongr; exact E_cube
    have e := map_pairs (fun i : Both => (scored k.1.2 (keep (shifted (c i) (half k.2)))).map fun d => (image k.1.2 d.1, d.2))
      (fun n : Both → ℤ => (∑ i, n i, true)) w v
    rw [← indep_map, PMF.map_comp] at e
    have t : (pairTest p keep).total A v = ∑' n : Both → ℤ, (∏ i, vote p (n i)) * ind ((∑ i, n i, true) = v) := by
      show ((tally p).map (·, true)) v = _
      rw [← mean_ind_eq, mean_map, tally, mean_map, mean]; simp only [indep_apply]
    rw [joint_eq, PMF.map_comp, t, ← ENNReal.tsum_mul_left]
    refine e.trans_le (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← mul_assoc]
    refine mul_le_mul_left ((prod_le_prod' fun i _ => one i (n i)).trans_eq ?_) _
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
    rfl
  release κ k g A tw c hc := by
    have q0 (w : Both → Common.Vec 6 Fq) : (pairTest p keep).onCosets κ k A c w =
      indep fun i : Both => onCoset' k.1.2 (-shifted c (half k.2)) (w i) := rfl
    refine ⟨fun y _ => ∏ i : Both, ξ (shifted c (half k.2)) (y i), fun w _ => ?_, fun y v => ?_⟩
    · simp only [q0, figures, ← ENNReal.prod_rpow_of_nonneg (zero_le_one.trans hα.le)]
      rw [mean_indep_prod _ fun _ y => ξ (shifted c (half k.2)) y ^ α]
      refine (prod_le_prod' fun i _ => (h _ g.1 _ (short hc g.2.1 g.2.2) _).2).trans ?_
      rwa [prod_const, card_univ, Fintype.card_coe]
    intro w
    rw [q0, indep_apply]
    by_cases hv : v = 0
    · subst hv
      have one (y : Pair) : nonce k.1.2 y * min (keep (shifted c (half k.2)) y) 1 ≤ .ofReal (1 + 1 / 2 ^ 100) * inside (image k.1.2 y) * p *
          onCoset' k.1.2 (-shifted c (half k.2)) (image k.1.2 y) y * ξ (shifted c (half k.2)) y := by
        rw [nonce_apply]
        calc _ ≤ E ^ 2 * inside (image k.1.2 y) * onCoset' k.1.2 0 (image k.1.2 y) y * (p * ξ (shifted c (half k.2)) y *
              .ofReal (densR dev (-shifted c (half k.2)) y / densR dev 0 y)) :=
              mul_le_mul' (mul_le_mul_left ((shows_near g.1).1 _) _) (cover _ _)
          _ = E ^ 2 * inside (image k.1.2 y) * p * ξ (shifted c (half k.2)) y * (onCoset' k.1.2 0 (image k.1.2 y) y *
              .ofReal (densR dev (-shifted c (half k.2)) y / densR dev 0 y)) := by ring
          _ ≤ E ^ 2 * inside (image k.1.2 y) * p * ξ (shifted c (half k.2)) y *
              (E * onCoset' k.1.2 (-shifted c (half k.2)) (image k.1.2 y) y) := mul_le_mul_right (coset_move g.1 _ _ _) _
          _ = E ^ 2 * E * inside (image k.1.2 y) * p * onCoset' k.1.2 (-shifted c (half k.2)) (image k.1.2 y) y *
              ξ (shifted c (half k.2)) y := by ring
          _ ≤ _ := by gcongr; exact E_cube
      rw [joint_zero]
      refine (prod_le_prod' fun i _ => one (y i)).trans_eq ?_
      rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_coe]
      rfl
    · by_cases hy : ∀ i, nonce k.1.2 (y i) ≠ 0
      · have i0 (i : Both) : inside (w i) ≠ 0 := fun z => hy i <| by
          rw [nonce_apply, nonpos_iff_eq_zero.1 (((shows_near g.1).1 _).trans_eq (by rw [z, mul_zero])), zero_mul]
        rw [show (pairTest p keep).top A v = ⊤ from if_neg hv, ENNReal.mul_top, ENNReal.top_mul, ENNReal.top_mul]
        · exact le_top
        · exact prod_ne_zero_iff.2 fun i _ => x0 _ _
        · exact prod_ne_zero_iff.2 fun i _ => coset_ne g.1 _ _
        · exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by norm_num [figures])).ne') (prod_ne_zero_iff.2 fun i _ => i0 i)
      · obtain ⟨i, hi⟩ := not_forall.1 hy
        rw [joint_eq, map_pairs _ fun n : Both → ℤ => (∑ i, n i, true), ENNReal.tsum_eq_zero.2 fun n => by
          rw [prod_eq_zero (mem_univ i) (by rw [scored_apply, not_not.1 hi, zero_mul]), zero_mul]]
        exact zero_le
  tail _ _ _ _ := by
    refine mean_le _ fun _ _ => mean_le _ fun v hv => (ind_neg ?_).trans_le zero_le
    obtain ⟨n, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact fun ⟨⟨_, a⟩, b⟩ => b ⟨rfl, a⟩
  tilt _ _ _ _ _ v := by
    have t : ((tally p).map ((), ·)) ((), v) = tally p v := by
      rw [← mean_ind_eq, mean_map, ← mean_ind_eq]; simp only [Prod.mk.injEq, true_and]
    show (pure () : PMF Unit) _ * ((tally p).map (·, true)).map (·.1) v ≤ .ofReal 1 * ((tally p).map ((), ·)) ((), v) ∧
      (v = 0 → (pure () : PMF Unit) _ * (if v = 0 then p ^ 2 else ⊤) ≤ .ofReal 1 * ((tally p).map ((), ·)) ((), v))
    rw [t, ENNReal.ofReal_one, one_mul, PMF.map_comp, show ((·.1) ∘ fun x : ℤ => (x, true)) = id from rfl, PMF.map_id]
    exact ⟨mul_le_of_le_one_left' (PMF.coe_le_one _ _), fun e => by
      rw [if_pos e, e, tally_zero hp]; exact mul_le_of_le_one_left' (PMF.coe_le_one _ _)⟩

/-! ## The toy -/
theorem len_neg (s : RealPair) : len dev (-s) = len dev s := by
  simp only [len, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_sq]
theorem one_sub_min (x : ℝ≥0∞) : 1 - min x 1 + x ≤ 1 + x ^ (45 : ℝ) := by
  rcases le_total x 1 with h | h
  · rw [min_eq_left h, tsub_add_cancel_of_le h]; exact le_self_add
  · rw [min_eq_right h, tsub_self, zero_add]
    exact le_add_left (ENNReal.le_rpow_self_of_one_le h (by norm_num))
theorem toy_votes {A : Mat} (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) {s : RealPair} (hs : len dev s ≤ 0.078) (w) (n : ℤ) :
    mean (onCoset' A 0 w) (fun y => vote (32⁻¹ * .ofReal (densR dev (-s) y / densR dev 0 y)) n) ≤ E * vote 32⁻¹ n := by
  have p1 : (32⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have m1 := moment d0 1 0 (-s) w (mass_ne hA 0 w).1
  simp only [ENNReal.rpow_one, sub_self, mul_zero, zero_div, zero_mul, exp_zero, ENNReal.ofReal_one, one_mul] at m1
  by_cases h0 : n = 0
  · simp only [h0, vote_zero, min_eq_left p1]
    refine (mean_mono _ fun y _ => min_le_left _ _).trans ?_
    rw [mean_mul, m1, mul_comm]
    exact mul_le_mul_left (near hA _ _ _).1 _
  by_cases h1 : n = 1
  · simp only [h1, vote_one, min_eq_left p1]
    have a := mean_mono (onCoset' A 0 w) fun y _ => one_sub_min (32⁻¹ * .ofReal (densR dev (-s) y / densR dev 0 y))
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 45 by norm_num)] at a
    rw [mean_add, mean_add, mean_mul, mean_mul, m1, moment d0 45 0 (-s) w (mass_ne hA 0 w).1, mean_const, sub_zero, len_neg] at a
    have x : ENNReal.ofReal (exp (45 * (45 - 1) / 2 * len dev s)) ≤ .ofReal (2 ^ 113) := ENNReal.ofReal_le_ofReal <| by
      calc _ ≤ exp (78 : ℕ) := exp_le_exp.2 (by push_cast; linarith)
        _ = exp 1 ^ 78 := (exp_one_pow 78).symm
        _ ≤ 2.7182818286 ^ 78 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
        _ ≤ _ := by norm_num
    have r := (near hA (0 + (1 : ℝ) • -s) 0 w).2
    have i : (32⁻¹ : ℝ≥0∞) = .ofReal (1 / 32) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    generalize mean (onCoset' A 0 w) _ = b at a ⊢
    have c : E * b + 32⁻¹ ≤ E * (1 + 32⁻¹ ^ (45 : ℝ) * (.ofReal (2 ^ 113) * E)) := calc
      _ = E * b + 32⁻¹ * 1 := by rw [mul_one]
      _ ≤ E * b + 32⁻¹ * (E * _) := by gcongr
      _ = E * (b + 32⁻¹ * _) := by ring
      _ ≤ _ := mul_le_mul_right (a.trans (by gcongr; exact (near hA _ _ _).1)) _
    refine (ENNReal.mul_le_mul_iff_right (one_pos.trans_le one_le_E).ne' ENNReal.ofReal_ne_top).1
      ((ENNReal.add_le_add_iff_right (a := 32⁻¹) (by simp)).1 (c.trans ?_))
    rw [i, E, ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      show (45 : ℝ) = (45 : ℕ) by norm_num, rpow_natCast]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [vote_other _ h0 h1, mean_const, mul_zero, le_refl]
theorem few_spoilt : spoilt (Stock.key.map ((), ·)) good ≤ 1 / 2 ^ 219 := by
  have g : mean (Common.unif Mat) (fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) ≤ 1 / 2 ^ 219 := goodMatrices
  unfold spoilt
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Smoothing.ofReal_half_pow, mean_unif_prod]
  refine mean_le _ fun ρ _ => le_trans (mean_mono _ fun A _ => ?_) g
  rw [mean_map]
  exact mean_le _ fun s hs => ind_mono fun n e => n ⟨e, Stock.key_short hs⟩
theorem half_ne {s : Pair} (hs : s ≠ 0) : half s ≠ 0 := fun e => by
  have r : real s = 0 := (smul_eq_zero.1 e).resolve_left (by norm_num)
  have a (j) : ((s.1 j : ℤ) : ℝ) = 0 := congrFun (congrArg Prod.fst r) j
  have b (j) : ((s.2 j : ℤ) : ℝ) = 0 := congrFun (congrArg Prod.snd r) j
  exact hs (Prod.ext (funext fun j => Int.cast_eq_zero.1 (a j)) (funext fun j => Int.cast_eq_zero.1 (b j)))
theorem toyMeets : ToyMeets := by
  have p1 : (32⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  refine ⟨fun α hα => ?_, few_spoilt, fun s hs _ => half_ne hs, ⟨_, fit_challenge⟩, ?_⟩
  · unfold toy
    refine meets (m := 1) hα le_rfl (by simp) p1 (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun s y => ?_) fun A hA s hs w =>
      ⟨toy_votes hA hs w, ?_⟩
    · rw [mul_one]; exact min_le_left _ _
    · simp only [ENNReal.one_rpow, mean_const, le_refl]
  · show ((tally 32⁻¹).map (·, true)) (0, true) = _
    rw [← mean_ind_eq, mean_map]
    simp only [Prod.mk.injEq, and_true, mean_ind_eq]
    rw [tally_zero p1, ← ENNReal.inv_pow]; norm_num

/-! ## The control -/
/-- A key whose second part has the constant polynomials 4. -/
def flatKey : Pair := (0, fun i => if i.modNat = 0 then 4 else 0)
theorem len_flat {c : Chal} (hc : Fit c) : len dev (shifted c (half flatKey)) = 21 / 4 / 10 ^ 6 := by
  have a (i : Fin (5 * 256)) : (shifted c (half flatKey)).1 i = 0 := by
    show scale c ((1 / 2 : ℝ) • fun j => (((0 : Common.Vec 5 ℤ) j : ℤ) : ℝ)) i = 0
    rw [scale_smul, Pi.smul_apply, ← cast_scale, scale_zero, Pi.zero_apply, Int.cast_zero, smul_zero]
  have b (i : Fin (6 * 256)) : (shifted c (half flatKey)).2 i = 2 * c i.modNat := by
    show scale c ((1 / 2 : ℝ) • fun j => ((flatKey.2 j : ℤ) : ℝ)) i = _
    have : scale c flatKey.2 i = c i.modNat * 4 := by
      rw [scale, ringMul, sum_eq_single 0]
      · simp only [flatKey, Negacyclic.modNat_pair, if_true, Fin.zero_le, sub_zero, Int.cast_id]
      · intro e _ he; simp only [flatKey, Negacyclic.modNat_pair, if_neg he, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    rw [scale_smul, Pi.smul_apply, ← cast_scale, this, smul_eq_mul]; push_cast; ring
  have s : ∑ k, (c k : ℝ) ^ 2 = 49 := by exact_mod_cast hc.1
  have w (a : Fin 6) (b : Fin 256) : dev.2 (finProdFinEquiv (a, b)) = if a = 0 then 28000 else 14000 :=
    if_congr (by rw [finProdFinEquiv_apply_val, Fin.ext_iff]; simp only [Fin.val_zero]; omega) rfl rfl
  unfold len
  rw [sum_eq_zero fun i _ => by rw [a, zero_pow two_ne_zero, zero_div], zero_add, sum_congr rfl fun i _ => by rw [b],
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [w, Negacyclic.modNat_pair, mul_pow, ← sum_div, ← mul_sum, s, Fin.sum_univ_six]
  norm_num [Fin.ext_iff]
theorem control_meets {α : ℝ} (hα : 1 < α) : control.Meets good (figures α (2 * exp (α * (α - 1) / 12))) := by
  have a : 0 ≤ α * (α - 1) := by nlinarith
  unfold control
  refine meets (m := .ofReal (exp (α * (α - 1) / 24)) * E) hα (by linarith [one_le_exp (show 0 ≤ α * (α - 1) / 12 by positivity)]) ?_ le_rfl
    (fun s y => .ofReal (densR dev 0 y / densR dev (-s) y))
    (fun s y => (ENNReal.ofReal_pos.2 (div_pos (densR_pos d0 _ _) (densR_pos d0 _ _))).ne') (fun s y => ?_) fun A hA s hs w =>
      ⟨fun n => by rw [mean_const]; exact le_mul_of_one_le_left' one_le_E, ?_⟩
  · rw [E, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← exp_nat_mul, mul_comm 2]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_of_eq ?_) (by norm_num) (by positivity) (exp_pos _).le)
    congr 1; push_cast; ring
  · rw [one_mul, ← ENNReal.ofReal_mul (div_pos (densR_pos d0 _ _) (densR_pos d0 _ _)).le, div_mul_div_cancel₀ (densR_pos d0 _ _).ne',
      div_self (densR_pos d0 _ _).ne', ENNReal.ofReal_one, min_self]
  · rw [moment d0 α (-s) 0 w (mass_ne hA _ w).1, zero_sub, neg_neg]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith))) (near hA _ _ _).1
theorem inside_zero : inside 0 ≠ 0 := by
  haveI : Fact (1 < q) := ⟨by norm_num [q]⟩
  have i : Inside 0 := fun _ => (neg_ne_zero.2 one_ne_zero).symm
  have u (w : Common.Vec 6 Fq) : Common.unif _ w ≠ 0 := by
    rw [Smoothing.unif_vec]; exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (by norm_num [q]) _))).ne'
  rw [inside, given_apply (event_ne_zero_iff.2 ⟨0, i, u 0⟩), if_pos i]
  exact mul_ne_zero (u 0) (ENNReal.inv_ne_zero.2 (event_ne_top _ _))
theorem controlFails : ControlFails := by
  refine ⟨fun _ => control_meets, fun top safe tilted n h hk hZ ht hα => ?_⟩
  obtain ⟨A, hA⟩ := good_exists
  have g : good () ((0, A), flatKey) := ⟨hA, size_le_iff_abs.2 fun _ => by simp [flatKey],
    size_le_iff_abs.2 fun i => by simp only [flatKey]; split_ifs <;> norm_num⟩
  set c := Glaze.Witness.challenge
  set s := shifted c (half flatKey)
  set F : ℝ≥0∞ := .ofReal (exp (1 / 2 ^ 40))
  have f {x : ℝ} (hx : x ≤ 1 + 1 / 2 ^ 40) : ENNReal.ofReal x ≤ F := ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (1 / 2 ^ 40 : ℝ)])
  have fE : E ≤ F := f (by norm_num)
  have sf : safe () () () c 0 := by
    by_contra z
    have t := h.tail () () c fit_challenge
    change mean (pure ()) (fun ω => mean ((tally 1).map (·, true)) fun v => ind ((∃ _ : Unit, v.1 = 0) ∧ ¬ (v.2 ∧ safe () () ω c v.1))) ≤ _ at t
    rw [mean_pure', mean_map] at t
    have : tally 1 0 ≤ .ofReal n.tail := by
      rw [← mean_ind_eq]; exact (mean_ind_mono _ fun v _ e => ⟨⟨(), e⟩, fun b => z (e ▸ b.2)⟩).trans t
    rw [tally_zero le_rfl, one_pow, ENNReal.one_le_ofReal] at this
    linarith
  have tp : top () 0 ≤ F := by
    have t := (h.tilt () () c fit_challenge () 0).2 sf
    change (pure () : PMF Unit) () * top () 0 ≤ _ at t
    rw [show (pure () : PMF Unit) () = 1 from PMF.pure_apply_self _, one_mul] at t
    exact t.trans ((mul_le_of_le_one_right' (PMF.coe_le_one _ _)).trans (f hZ))
  obtain ⟨Ξ, hm, hr⟩ := h.release () _ g () (fun _ => ()) c fit_challenge
  let ξ (y : Pair) : ℝ≥0∞ := .ofReal (densR dev 0 y / densR dev (-s) y)
  have hm : mean (indep fun _ : Both => onCoset' A (-s) 0) (Ξ · 0 ^ n.α) ≤ .ofReal n.M := hm (fun _ => 0) 0
  have one (y : Pair) : inside (image A y) * onCoset' A (-s) (image A y) y * ξ y ≤ F ^ 3 * nonce A y := by
    rw [nonce_apply, mul_assoc]
    calc _ ≤ E ^ 2 * shows A (image A y) * (E * onCoset' A 0 (image A y) y) := mul_le_mul' ((shows_near hA).2 _) (coset_move hA _ _ _)
      _ = E ^ 3 * (shows A (image A y) * onCoset' A 0 (image A y) y) := by ring
      _ ≤ _ := by gcongr
  have low (y : Both → Pair) (hy : y ∈ (indep fun _ : Both => onCoset' A (-s) 0).support) : ∏ i, ξ (y i) ≤ F ^ 9 * Ξ y 0 := by
    have z (i : Both) : image A (y i) = 0 := by
      by_contra e
      exact hy (by rw [indep_apply]; exact prod_eq_zero (mem_univ i) (by rw [coset_apply hA, Proof.dens, if_neg e, zero_mul]))
    have r : (pairTest 1 fun _ _ => 1).joint () ((0, A), flatKey) () (fun _ => ()) (fun _ => c) (y, 0, true) ≤
      .ofReal n.k ^ 2 * (∏ i, inside (image A (y i))) * top () 0 *
        (indep fun i : Both => onCoset' A (-s) (image A (y i))) y * Ξ y 0 := hr y 0
    rw [joint_zero, indep_apply] at r
    simp only [min_self, mul_one] at r
    have o := prod_le_prod' fun i (_ : i ∈ univ) => one (y i)
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, card_univ, Fintype.card_fin] at o
    refine (ENNReal.mul_le_mul_iff_right (a := (∏ i, inside (image A (y i))) * ∏ i, onCoset' A (-s) (image A (y i)) (y i))
      (mul_ne_zero (prod_ne_zero_iff.2 fun i _ => z i ▸ inside_zero) (prod_ne_zero_iff.2 fun i _ => coset_ne hA _ _))
      (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => PMF.apply_ne_top _ _) (ENNReal.prod_ne_top fun i _ => PMF.apply_ne_top _ _))).1
      (o.trans ?_)
    calc _ ≤ (F ^ 3) ^ 2 * (F ^ 2 * (∏ i, inside (image A (y i))) * F * (∏ i, onCoset' A (-s) (image A (y i)) (y i)) * Ξ y 0) :=
          mul_le_mul_right (r.trans (by gcongr; exact f hk)) _
      _ = _ := by ring
  have α0 : 0 ≤ n.α := by linarith
  have up := mean_mono _ fun y hy => ENNReal.rpow_le_rpow (low y hy) α0
  simp only [ENNReal.mul_rpow_of_nonneg _ _ α0, ← ENNReal.prod_rpow_of_nonneg α0] at up
  rw [mean_mul, mean_indep_prod _ fun _ y => ξ y ^ n.α, prod_const, card_univ, Fintype.card_coe, card_univ, Fintype.card_fin,
    moment d0 n.α (-s) 0 0 (mass_ne hA _ _).1, zero_sub, neg_neg, len_flat fit_challenge] at up
  have fin : ENNReal.ofReal (exp (n.α * (n.α - 1) / 2 * (21 / 4 / 10 ^ 6))) ^ 2 ≤ F ^ 2 * ((F ^ 9) ^ n.α * .ofReal n.M) := calc
    _ = (ENNReal.ofReal (exp (n.α * (n.α - 1) / 2 * (21 / 4 / 10 ^ 6))) * 1) ^ 2 := by rw [mul_one]
    _ ≤ (ENNReal.ofReal (exp (n.α * (n.α - 1) / 2 * (21 / 4 / 10 ^ 6))) * (F * _)) ^ 2 := by
        gcongr; exact (near hA (-s + n.α • s) (-s) 0).2.trans (mul_le_mul_left fE _)
    _ = F ^ 2 * _ := by rw [mul_left_comm, mul_pow]
    _ ≤ _ := mul_le_mul_right (up.trans (mul_le_mul_right hm _)) _
  have M0 : 0 ≤ n.M := zero_le_one.trans h.ranges.2.2.2.1
  simp only [F, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← exp_add] at fin
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← div_le_iff₀' (exp_pos _), ← exp_sub] at fin
  refine (exp_le_exp.2 ?_).trans fin
  push_cast
  nlinarith
end JointTest.Witness
