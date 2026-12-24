import ExactSeeds.Proof.OneTunedRound
import Common.Tools.StatDist
/-! # The simulated plan covers passes of the stock signer and refused views

The simulation asks the stock signer at a tuned rate, so that it shows a signature with a chance between the chance `p` of a
stock pass and the chance `a` of a simulated pass. Else it draws a refused view in proportion to a measure of total mass at
most `(1 + δ/4)(1 - a)`. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact hiding View Shown Forger game toStock Unforgeable Asks up toReal_le_add
open scoped BigOperators ENNReal
variable {β : Type}

theorem mean_option (p : PMF (Option β)) (F : ℝ≥0∞) (G : β → ℝ≥0∞) :
    mean p (fun o => o.elim F G) = p none * F + ∑' x, p (some x) * G x := tsum_option _

/-- The first answer among `n` runs, in the mean. -/
theorem mean_first (p : Plain (Option β)) (n : ℕ) (F : ℝ≥0∞) (G : β → ℝ≥0∞) :
    mean (law (firstSome p n)) (fun o => o.elim F G) =
      law p none ^ n * F + (∑ j ∈ range n, law p none ^ j) * mean (law p) fun o => o.elim 0 G := by
  rw [mean_option, mean_option, first_none]
  simp only [first_some_eq, mul_zero, zero_add, mul_assoc, ENNReal.tsum_mul_left]

theorem elim_le_one {F : ℝ≥0∞} {G : β → ℝ≥0∞} (hF : F ≤ 1) (hG : ∀ x, G x ≤ 1) (o : Option β) : o.elim F G ≤ 1 := by
  cases o
  · exact hF
  · exact hG _

theorem toReal_first (p : Plain (Option β)) (n : ℕ) {F : ℝ≥0∞} {G : β → ℝ≥0∞} (hF : F ≤ 1) (hG : ∀ x, G x ≤ 1) :
    (mean (law (firstSome p n)) fun o => o.elim F G).toReal =
      pr p none ^ n * F.toReal + (∑ j ∈ range n, pr p none ^ j) * (mean (law p) fun o => o.elim 0 G).toReal := by
  have fin : ∑ j ∈ range n, law p none ^ j ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)
  rw [mean_first, ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.pow_ne_top (PMF.apply_ne_top _ _))
    (ne_top_of_le_ne_top ENNReal.one_ne_top hF))
    (ENNReal.mul_ne_top fin (mean_ne_top _ (elim_le_one zero_le_one hG))), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_pow]
  rfl

/-- The chance of an answer. -/
theorem toReal_some (p : Plain (Option β)) : (mean (law p) fun o => o.elim 0 fun _ => 1).toReal = 1 - pr p none := by
  have h : mean (law p) (fun o => o.elim 1 fun _ => 1) = 1 :=
    (mean_congr _ fun o _ => by cases o <;> rfl).trans (mean_const _ 1)
  rw [mean_option, mul_one] at h
  have fin : ∑' x, law p (some x) * 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans h.le)
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) fin, ENNReal.toReal_one] at e
  rw [mean_option, mul_zero, zero_add, pr]
  linarith

theorem toReal_some_le (p : Plain (Option β)) {G : β → ℝ≥0∞} (hG : ∀ x, G x ≤ 1) :
    (mean (law p) fun o => o.elim 0 G).toReal ≤ 1 - pr p none := by
  rw [← toReal_some]
  refine ENNReal.toReal_mono (mean_ne_top _ (elim_le_one zero_le_one fun _ => le_rfl)) (mean_mono _ fun o _ => ?_)
  cases o
  · exact le_rfl
  · exact hG _

theorem toReal_choose (d : Plain (Option Bool)) {U V : ℝ≥0∞} (hU : U ≠ ⊤) (hV : V ≠ ⊤) :
    (mean (law d) fun z => if z = some true then U else V).toReal =
      pr d (some true) * U.toReal + (1 - pr d (some true)) * V.toReal := by
  have h := pr_sum d
  rw [Common.mean, tsum_fintype, ENNReal.toReal_sum fun z _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> assumption)]
  simp only [Fintype.sum_option, Fintype.sum_bool, reduceCtorEq, if_false, if_true, Option.some.injEq,
    Bool.false_eq_true, ENNReal.toReal_mul, pr] at h ⊢
  rw [← h]
  ring

/-- A stock pass signs at most `fine A / 2` more often than a simulated view passes. -/
theorem stock_rate (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) :
    1 - pr (Stock.attempt (fixedHash H) 55 A s mu) none ≤ passRate H (image A s) mu + fine A / 2 := by
  have e : (Stock.attempt (fixedHash H) 55 A s mu : Plain (Option Sig)) =
      (fun b => (keyedOut H A s mu (modq b)).2) <$> sample (boxInt 5 (-524287) 1048575) := by
    rw [← stockAttempt, prog_map_eq, attempt_bind]
    rfl
  have hc : (chanceOf (attempt (fixedHash H) A s mu) fun r => Passes r.1.2.2) =
      chanceOf (sample (boxInt 5 (-524287) 1048575)) fun b => Passes (keyedOut H A s mu (modq b)).1.2.2 := by
    simp only [chanceOf, attempt_bind]
  have ep : pr (Stock.attempt (fixedHash H) 55 A s mu) none =
      1 - chanceOf (attempt (fixedHash H) A s mu) fun r => Passes r.1.2.2 := by
    rw [e, hc, ← chanceOf_not]
    refine pr_none fun b => ?_
    simp only [keyedOut]
    split_ifs with h <;> simp [h]
  rw [ep, sub_sub_cancel]
  exact one_test H (A := A) (mu := mu) k1 k2 fun v => pure (decide (Passes v.2.2))

theorem rate_nonneg {n : ℕ} (σ : Sorting n) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : 0 ≤ σ.rate r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg r0 _) (pow_nonneg (sub_nonneg.2 r1) _)
theorem delta_nonneg (σ : Slots) : 0 ≤ σ.delta :=
  add_nonneg (add_nonneg (rate_nonneg _ (by norm_num) (by norm_num)) (rate_nonneg _ (by norm_num) (by norm_num)))
    (rate_nonneg _ (by norm_num) (by norm_num))

set_option exponentiation.threshold 500 in
theorem caps_small : (1 / 2 ^ 300 + 0.6 ^ 420 : ℝ) ≤ 1 / 2 ^ 299 := by norm_num

/-- The mean over the simulated plan, with the draw and the answer split out. -/
theorem mean_top (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (msg : Bytes) (p : Plan)
    (Φ : Plan → ℝ≥0∞) :
    let mu := muOf H a (image a.2 s) msg
    let F := mean (law (firstSome (refusedRound (fixedHash H) S (image a.2 s) mu) 420)) fun o => o.elim (Φ .blank) Φ
    (mean (law ((signed H S L a s).top p msg)) fun x => Φ x.2) =
      mean (law (firstSome (roundOf (allFail (fixedHash H) (image a.2 s) mu) L) 300)) fun z =>
        if z = some true then mean (law (firstSome (Stock.attempt (fixedHash H) 55 a.2 s mu) (L + 1))) fun o =>
          o.elim F fun σ => Φ (planOf H a.2 (image a.2 s) σ) else F := by
  intro mu F
  have hF : (mean (law (refused (fixedHash H) S (image a.2 s) mu)) Φ) = F := by
    rw [refused, law_map, mean_map]
    exact congrArg _ (funext fun o => by cases o <;> rfl)
  have last (o : Option Sig) : (mean (law (o.elim (refused (fixedHash H) S (image a.2 s) mu)
      (accepted (fixedHash H) a.2 (image a.2 s)) >>= fun p => pure (p.w1, p))) fun x : Tops × Plan => Φ x.2) =
      o.elim F fun σ => Φ (planOf H a.2 (image a.2 s) σ) := by
    rw [law_bind, mean_bind]
    simp only [law_pure, mean_pure]
    cases o with
    | none => exact hF
    | some σ => exact (congrArg (mean · Φ) (law_pure (planOf H a.2 (image a.2 s) σ))).trans (mean_pure _ _)
  show mean (law (firstSome (roundOf (allFail (fixedHash H) (image a.2 s) mu) L) 300 >>= fun z =>
    if z = some true then firstSome (Stock.attempt (fixedHash H) 55 a.2 s mu) (L + 1) >>= _ else pure none >>= _)) _ = _
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun z => ?_)
  split_ifs
  · rw [law_bind, mean_bind]
    exact congrArg _ (funext last)
  · exact last none

/-- The inequality between the parts, on real numbers. -/
theorem tuned_le {p a X y n k c τ F e : ℝ} {L : ℕ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 0.1954) (X0 : 0 ≤ X)
    (hX : X ≤ p) (y0 : 0 ≤ y) (hy : y ≤ 1 - n) (n0 : 0 ≤ n) (n1 : n ≤ 0.6) (k1 : 1 ≤ k) (hk : 2 * (1 - n) ≤ k * (1 - a))
    (e0 : 0 ≤ e) (he : p ≤ a + e) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 2 ^ 300) (hc : c * ∑ i ∈ range (L + 1), (1 - a) ^ i = 1 - τ)
    (hF : (∑ j ∈ range 420, n ^ j) * y ≤ F) :
    X + 2 * y ≤ k * (c * ((1 - p) ^ (L + 1) * F + (∑ i ∈ range (L + 1), (1 - p) ^ i) * X) + (1 - c) * F +
      (e + 1 / 2 ^ 299)) := by
  have pos : 0 < 1 - n := by linarith
  obtain ⟨R, rfl⟩ : ∃ R, y = (1 - n) * R := ⟨y / (1 - n), (mul_div_cancel₀ _ pos.ne').symm⟩
  have R0 : 0 ≤ R := le_of_mul_le_mul_left (by linarith) pos
  have R1 : R ≤ 1 := le_of_mul_le_mul_left (by linarith) pos
  have F0 : 0 ≤ F := (mul_nonneg (sum_nonneg fun j _ => pow_nonneg n0 j) y0).trans hF
  rw [← mul_assoc, geom_sum_mul_neg] at hF
  have small : τ + n ^ 420 ≤ 1 / 2 ^ 299 := (add_le_add τ1 (pow_le_pow_left₀ n0 n1 420)).trans caps_small
  generalize (1 / 2 ^ 299 : ℝ) = cap at small ⊢
  have σ0 := pow_nonneg n0 420
  generalize n ^ 420 = σ at hF small σ0
  have a2 : 0 ≤ 1 - a := by linarith
  have main := parts_le (S := X) (X := (1 - a) * R) (Y := (1 - a) * R) (e := e) (σ := σ) p0 p1 a0 (by linarith) X0 hX
    (mul_nonneg a2 R0) (by nlinarith) (by linarith) (by linarith) τ0 σ0 hc F0
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hF a2)
  have k0 : 0 ≤ k := by linarith
  calc X + 2 * ((1 - n) * R) ≤ k * (X + (1 - a) * R) := by
        nlinarith [mul_le_mul_of_nonneg_right hk R0, mul_le_mul_of_nonneg_right k1 X0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (main.trans (by linarith)) k0

theorem tuned_of (total : Total) : Tuned := by
  intro H S L a s msg p Φ k1 k2 hΦ mu
  have e0 : 0 ≤ fine a.2 / 2 := div_nonneg (Common.Regularity.Main.meanFine.1 _) zero_le_two
  have kk : 1 ≤ 1 + S.σ.delta / 4 := by linarith [delta_nonneg S.σ]
  have a0 : 0 ≤ passRate H (image a.2 s) mu := (Pr'_range _).1
  have a1 : passRate H (image a.2 s) mu ≤ 0.1954 := seldom H _ mu
  obtain ⟨low, high⟩ := total H S (image a.2 s) mu
  rw [← roundForm] at low high ⊢
  rw [mean_top]
  obtain ⟨τ, τ0, τ1, hc⟩ := draw_law (L := L) (run := allFail (fixedHash H) (image a.2 s) mu)
    (allFail_true H (image a.2 s) mu) 300
  have rate := stock_rate H a.2 s mu k1 k2
  generalize refusedRound (fixedHash H) S (image a.2 s) mu = rr at low high ⊢
  generalize Stock.attempt (fixedHash H) 55 a.2 s mu = st at rate ⊢
  generalize firstSome (roundOf (allFail (fixedHash H) (image a.2 s) mu) L) 300 = d at hc ⊢
  have one : (mean (law rr) fun o => o.elim 0 fun _ => 1) ≠ ⊤ := mean_ne_top _ (elim_le_one zero_le_one fun _ => le_rfl)
  have two : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have low' := ENNReal.toReal_mono (ENNReal.mul_ne_top two one) low
  have high' := ENNReal.toReal_mono ENNReal.ofReal_ne_top high
  rw [ENNReal.toReal_mul, toReal_some, ENNReal.toReal_ofNat] at low' high'
  rw [ENNReal.toReal_ofReal (by norm_num)] at low'
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))] at high'
  have hG : ∀ σ, Φ (planOf H a.2 (image a.2 s) σ) ≤ 1 := fun _ => hΦ _
  have F1 : (mean (law (firstSome rr 420)) fun o => o.elim (Φ .blank) Φ) ≤ 1 := mean_le_one _ (elim_le_one (hΦ _) hΦ)
  have hF : (∑ j ∈ range 420, pr rr none ^ j) * (mean (law rr) fun o => o.elim 0 Φ).toReal ≤
      (mean (law (firstSome rr 420)) fun o => o.elim (Φ .blank) Φ).toReal := by
    rw [toReal_first _ _ (hΦ _) hΦ]
    exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg (pr_nonneg _ _) _) ENNReal.toReal_nonneg)
  generalize (mean (law (firstSome rr 420)) fun o => o.elim (Φ .blank) Φ) = F at F1 hF ⊢
  have U1 : (mean (law (firstSome st (L + 1))) fun o => o.elim F fun σ => Φ (planOf H a.2 (image a.2 s) σ)) ≤ 1 :=
    mean_le_one _ (elim_le_one F1 hG)
  have tX := mean_ne_top (law st) (elim_le_one zero_le_one hG)
  have tY := ENNReal.mul_ne_top two (mean_ne_top (law rr) (elim_le_one zero_le_one hΦ))
  have tS : (mean (law d) fun z => if z = some true then mean (law (firstSome st (L + 1))) fun o =>
      o.elim F fun σ => Φ (planOf H a.2 (image a.2 s) σ) else F) ≠ ⊤ :=
    mean_ne_top _ fun z => by split_ifs <;> assumption
  have cap0 : (0 : ℝ) ≤ fine a.2 / 2 + 1 / 2 ^ 299 := add_nonneg e0 (div_nonneg zero_le_one (pow_nonneg zero_le_two _))
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨tX, tY⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨tS, ENNReal.ofReal_ne_top⟩))).1 ?_
  rw [ENNReal.toReal_add tX tY, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add tS ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal cap0, ENNReal.toReal_ofReal (zero_le_one.trans kk), ENNReal.toReal_ofNat,
    toReal_choose _ (ne_top_of_le_ne_top ENNReal.one_ne_top U1) (ne_top_of_le_ne_top ENNReal.one_ne_top F1),
    toReal_first _ _ F1 hG]
  have main := tuned_le (p := 1 - pr st none) (L := L) (sub_nonneg.2 (pr_le_one _ _)) (sub_le_self _ (pr_nonneg _ _)) a0 a1
    ENNReal.toReal_nonneg (toReal_some_le st hG) ENNReal.toReal_nonneg (toReal_some_le rr hΦ) (pr_nonneg _ _)
    (by linarith) kk high' e0 rate τ0 τ1 hc hF
  rwa [sub_sub_cancel] at main
end ExactSeeds.Proof.One
