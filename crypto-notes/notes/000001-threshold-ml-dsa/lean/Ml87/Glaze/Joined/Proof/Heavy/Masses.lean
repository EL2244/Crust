import Ml87.Glaze.Joined.Proof.Heavy.Turned
import Ml87.Glaze.Joined.Proof.Heavy.MassCheck
import Ml87.Glaze.Centred.Game.Proof.Figures.SphereTails
-- A copy of `Glaze.Joined.Proof.Heavy.Masses` at the constants of ML-DSA-87.
/-! # The masses of the proposals -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Game.Heavy (shape)
open Check
variable {L : Line}

/-! ## One cheater -/
theorem abs_le_cosh (n : ℕ) (z : ℝ) : exp |z| ≤ front n * (exp (slope n * z) + exp (-slope n * z)) := by
  have key (y : ℝ) : exp y ≤ 0.505 * (exp (8 * y) + exp (-8 * y)) := by
    have c := convexOn_exp.2 (Set.mem_univ (8 * y - 0.1099)) (Set.mem_univ (-8 * y + 0.1413)) (show (0 : ℝ) ≤ 9 / 16 by norm_num) (show (0 : ℝ) ≤ 7 / 16 by norm_num) (by norm_num)
    have a : exp (-0.1099) ≤ 0.8977 := (exp_le_ex (q := -0.1099) (by norm_num) (by norm_num)).trans
      (((Rat.cast_le (K := ℝ)).2 (by decide +kernel : ex (-0.1099) ≤ 0.8977)).trans (by norm_num))
    have b : exp 0.1413 ≤ 1.154 := (exp_le_ex (q := 0.1413) (by norm_num) (by norm_num)).trans
      (((Rat.cast_le (K := ℝ)).2 (by decide +kernel : ex 0.1413 ≤ 1.154)).trans (by norm_num))
    simp only [smul_eq_mul, sub_eq_add_neg] at c
    rw [show 9 / 16 * (8 * y + -0.1099) + 7 / 16 * (-8 * y + 0.1413) = y by ring, exp_add, exp_add] at c
    nlinarith [exp_pos (8 * y), exp_pos (-8 * y)]
  unfold front slope
  split_ifs <;> push_cast <;> rcases abs_cases z with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact key z
  · simpa [add_comm] using key (-z)
  · simpa using (exp_pos (-z)).le
  · simpa using (exp_pos z).le
theorem up_le {c x : ℝ} {q a b : ℚ} (e : c = q) (h : a ≤ x ∧ x ≤ b) : c * x ≤ up q a b := by
  subst e
  rw [up, Rat.cast_max, Rat.cast_mul, Rat.cast_mul]
  rcases le_total 0 (q : ℝ) with c | c
  exacts [le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 c), le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 c)]
/-- The box holds the reals of the line. -/
structure Holds (L : Line) (X : Box) : Prop where
  (t : X.t₀ ≤ L.t ∧ L.t ≤ X.t₁) (c : X.c₀ ≤ L.Ct ∧ L.Ct ≤ X.c₁) (B : 0 ≤ L.B ∧ L.B ≤ X.B) (slack : 0 ≤ L.slack) (low : (0 : ℝ) ≤ X.t₀)
theorem lintegral_line (a γ : ℝ) : ∫⁻ u, .ofReal (exp (a + γ * u)) ∂projLaw 256 1 ≤ .ofReal (exp (a + γ ^ 2 / 514)) := by
  have := projLaw_prob 256 1
  have i : Integrable (fun u => exp (γ * u)) (projLaw 256 1) := .of_bound (by fun_prop) (exp |γ|) ((projLaw_ae_bound 256 1 zero_le_one).mono fun u hu => by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 ((le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) hu))))
  simp only [exp_add]
  rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (.of_forall fun _ => by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Qty.projLaw_mgf γ) (exp_pos _).le)
theorem shell_le {X : Box} (hX : Holds L X) {σ : ℤ} {s : ℚ} (s0 : (0 : ℝ) ≤ s) {n : ℕ} (hn : n < 63) (ok : cheatOk L X σ s = true) {β : ℝ} (β0 : 0 ≤ β) (β1 : β ≤ 4101 / 4096 * L.B) :
    ∫⁻ u, .ofReal (exp (s * (peak (σ * L.t) L.t (lowEnd n / 2 ^ 10) (highEnd n / 2 ^ 10) (β * u) + σ * L.Ct + L.slack * unit + 2 / 10 ^ 6 + L.B / 12))) ∂projLaw 256 1 ≤
      .ofReal (shellUp L X σ s n) := by
  obtain ⟨o1, o2⟩ := of_decide_eq_true (List.all_eq_true.1 ok n (List.mem_range.2 hn))
  obtain ⟨t1, t2⟩ := Qty.tables _ hn
  have f0 : (0 : ℝ) ≤ front n := by unfold front; split_ifs <;> norm_num
  have u1 : unit ≤ (Qty.lnHi : ℝ) / (3 * 2 ^ 37) := div_le_div_of_nonneg_right Qty.log_two_mem.2 (by norm_num)
  have sl : (0 : ℝ) ≤ L.slack := by exact_mod_cast hX.slack
  rw [t1, t2, Int.cast_natCast, Int.cast_natCast]
  set l : ℝ := lowTable.getD n 0 / 2 ^ 10 with hl
  set h : ℝ := highTable.getD n 0 / 2 ^ 10 with hh
  let a (μ : ℚ) : ℝ := s * σ * L.Ct + s * (L.slack * unit + 2 / 10 ^ 6 + L.B / 12) + s * ((h - l) ^ 2 / 8 - σ * (l ^ 2 + h ^ 2) / 4 - μ * σ * (h ^ 2 - l ^ 2) / 4) * L.t
  let γ (μ : ℚ) : ℝ := s * β * ((l + h) / 2 + μ * (h - l) / 2)
  have one (μ : ℚ) (o : cheatExp L X σ s n μ ≤ 4096) : ∫⁻ u, .ofReal (exp (a μ + γ μ * u)) ∂projLaw 256 1 ≤ .ofReal (ex (cheatExp L X σ s n μ)) := by
    refine (lintegral_line ..).trans (ENNReal.ofReal_le_ofReal (exp_le_ex ?_ o))
    have p1 := up_le (c := s * σ) (q := s * σ) (by push_cast; rfl) hX.c
    have p2 := up_le (c := s * ((h - l) ^ 2 / 8 - σ * (l ^ 2 + h ^ 2) / 4 - μ * σ * (h ^ 2 - l ^ 2) / 4))
      (q := s * (((highTable.getD n 0 : ℚ) / 2 ^ 10 - lowTable.getD n 0 / 2 ^ 10) ^ 2 / 8 - σ * (((lowTable.getD n 0 : ℚ) / 2 ^ 10) ^ 2 + ((highTable.getD n 0 : ℚ) / 2 ^ 10) ^ 2) / 4 -
        μ * σ * (((highTable.getD n 0 : ℚ) / 2 ^ 10) ^ 2 - ((lowTable.getD n 0 : ℚ) / 2 ^ 10) ^ 2) / 4)) (by rw [hl, hh]; push_cast; rfl) hX.t
    have p3 : s * (L.slack * unit + 2 / 10 ^ 6 + L.B / 12) ≤ s * (L.slack * ((Qty.lnHi : ℝ) / (3 * 2 ^ 37)) + 2 / 10 ^ 6 + X.B / 12) := by gcongr; exact hX.B.2
    have p4 : γ μ ^ 2 ≤ (s * (4101 / 4096 * X.B) * ((l + h) / 2 + μ * (h - l) / 2)) ^ 2 := by
      simp only [γ, mul_pow]
      gcongr
      rw [← mul_pow]
      exact pow_le_pow_left₀ β0 (by linarith [hX.B.2]) 2
    rw [cheatExp]
    generalize up (s * σ) X.c₀ X.c₁ = y at p1 ⊢
    generalize up _ X.t₀ X.t₁ = y' at p2 ⊢
    push_cast
    simp only [a]
    rw [← hl, ← hh]
    linarith
  have pos {q : ℚ} (o : q ≤ 4096) : (0 : ℝ) ≤ ex q := (exp_pos _).le.trans (exp_le_ex le_rfl o)
  rw [shellUp, Rat.cast_mul, Rat.cast_add, ENNReal.ofReal_mul f0, ENNReal.ofReal_add (pos o1) (pos o2)]
  refine le_trans (lintegral_mono fun u => ?_) ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
    (mul_le_mul_right ((lintegral_add_left (by fun_prop) _).trans_le (add_le_add (one _ o1) (one _ o2))) _))
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul f0]
  refine ENNReal.ofReal_le_ofReal ?_
  have c := mul_le_mul_of_nonneg_left (abs_le_cosh n (s * ((h - l) / 2 * (β * u) - σ * L.t * (h ^ 2 - l ^ 2) / 4))) (exp_pos (a 0 + γ 0 * u)).le
  rw [← exp_add, mul_left_comm (exp _), mul_add (exp _), ← exp_add, ← exp_add] at c
  refine (exp_le_exp.2 ?_).trans (c.trans_eq ?_)
  · have b1 := le_abs_self ((h - l) / 2 * (β * u) - σ * L.t * (h ^ 2 - l ^ 2) / 4)
    have b2 := neg_le_abs ((h - l) / 2 * (β * u) - σ * L.t * (h ^ 2 - l ^ 2) / 4)
    have m : max (l * (β * u) - σ * L.t * l ^ 2 / 2) (h * (β * u) - σ * L.t * h ^ 2 / 2) ≤
        (l + h) / 2 * (β * u) - σ * L.t * (l ^ 2 + h ^ 2) / 4 + |(h - l) / 2 * (β * u) - σ * L.t * (h ^ 2 - l ^ 2) / 4| := max_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left m s0
    rw [abs_mul, abs_of_nonneg s0, peak]
    simp only [a, γ]; push_cast; linarith
  · simp only [a, γ]; push_cast; congr 3 <;> ring
theorem sum_shells (F : ℕ → ℝ≥0∞) : ∑ j : Shifts, F (shell j.1 j.2) = ∑ n ∈ range 63, (if n < 31 then 32 else 1) * F n := by
  have e : ∑ j : Shifts, F (shell j.1 j.2) = ∑ a ∈ range 32, ∑ b ∈ range 32, F (if a < 31 then a else 31 + b) := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range fun a => ∑ b ∈ range 32, F (if a < 31 then a else 31 + b)]
    exact sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (fun b => F (if a.val < 31 then a.val else 31 + b)) 32
  rw [e, sum_range_succ, show 63 = 31 + 32 from rfl, sum_range_add]
  congr 1
  · exact sum_congr rfl fun a ha => by simp [mem_range.1 ha]
  · exact sum_congr rfl fun b _ => by simp
theorem mean_shells (f : ℕ → ℚ) (pos : ∀ n < 63, (0 : ℝ) ≤ f n) (i i' : ZMod 32) : mean (Common.unif Shifts) (fun j => .ofReal (f (shell (i + j.1) (i' + j.2)))) ≤
    .ofReal (Qty.ru (((List.range 63).map fun n => (if n < 31 then 32 else 1) * f n).sum / 1024)) := by
  have e := mean_unif_equiv (Equiv.addLeft (i, i')) fun j : Shifts => ENNReal.ofReal (f (shell j.1 j.2))
  refine (le_of_eq e).trans ?_
  rw [mean_unif, sum_shells fun n => .ofReal (f n)]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (Qty.le_ru' le_rfl))
  rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num), show ((List.range 63).map fun n => (if n < 31 then 32 else 1) * f n).sum =
    ∑ n ∈ range 63, (if n < 31 then 32 else 1) * f n from rfl, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg fun n hn => by
    have := pos n (mem_range.1 hn); split_ifs <;> push_cast <;> positivity]
  exact congrArg₂ (· / ·) (sum_congr rfl fun n _ => by split_ifs <;> simp [ENNReal.ofReal_mul]) (by simp)
theorem shellUp_nonneg {X : Box} {σ s : ℚ} (ok : cheatOk L X σ s = true) (n : ℕ) (hn : n < 63) : (0 : ℝ) ≤ shellUp L X σ s n := by
  obtain ⟨o1, o2⟩ := of_decide_eq_true (List.all_eq_true.1 ok n (List.mem_range.2 hn))
  have f0 : (0 : ℝ) ≤ front n := by unfold front; split_ifs <;> norm_num
  have a := (exp_pos _).le.trans (exp_le_ex le_rfl o1)
  have b := (exp_pos _).le.trans (exp_le_ex le_rfl o2)
  rw [shellUp, Rat.cast_mul, Rat.cast_add]; positivity
theorem turnedMass_le (hL : L ∈ lines) {X : Box} (hX : Holds L X) {c : Chal} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {s : ℚ} (s0 : (0 : ℝ) ≤ s) (ok : cheatOk L X σ s = true)
    {x : Entry} (hx : Sized L c x) : turnedMass L c σ s x ≤ .ofReal (cheatUp L X σ s) := by
  have := projLaw_prob 256 1
  refine (lintegral_prod_le _).trans ?_
  rw [Game.Heavy.Turned.lintegral_unif]
  refine le_trans (mean_mono _ fun j _ => ?_) (mean_shells (shellUp L X σ s) (shellUp_nonneg ok) x.j x.j')
  simp only [bound, boundAt_eq]
  exact shell_le hX s0 (Qty.shell_lt ..) ok (by positivity) (norm_mul_le hL hσ hx)
theorem turnedMass_zero (c : Chal) (σ : ℤ) (x : Entry) : turnedMass L c σ 0 x = 1 := by simp [turnedMass]

/-! ## The points -/
theorem point_unit (y : ℤ × ℕ) : point y * unit = y.1 * log 2 + y.2 * unit := by
  rw [point, Qty.Honest.log_two_eq]; push_cast; ring
theorem mean_tooth (g : ℕ → ℝ) (g0 : ∀ n, 0 ≤ g n) : mean L.tooth (fun n => .ofReal (g n)) = .ofReal (((teeth L).map g).sum / (teeth L).length) := by
  have one {n : ℕ} [NeZero n] (l : List ℕ) (h : l.length = n) : mean ((Common.unif (Fin n)).map (l.getD · 0)) (fun n => .ofReal (g n)) = .ofReal ((l.map g).sum / l.length) := by
    subst h
    simp only [mean_map, Lean.Internal.coeM, mean_bind', mean_pure']
    rw [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => g0 _, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (NeZero.pos _)), ← Fin.sum_univ_fun_getElem]
    simp
  rw [Line.tooth, teeth]
  split_ifs
  exacts [one (n := 64) _ rfl, one (n := 128) _ rfl]
theorem sum_low {s : ℕ} (s1 : 11 ≤ s) (s2 : s ≤ 110) : ∑' y, pointMass L (Set.Iio 0) s y ≤ .ofReal (lowUp' L s) := by
  have inj : Function.Injective fun j : ℕ => -1 - (j : ℤ) := fun a b h => by simpa using h
  have geo : ∑' K : ℤ, (if K ∈ Set.Iio (0 : ℤ) then 2 ^ (-(K + 1)) * ENNReal.ofReal (exp (s * (K * log 2))) else 0) ≤ .ofReal (2⁻¹ ^ s * 1.001) := by
    have r1 : (2 * 2⁻¹ ^ s : ℝ) ≤ 2 * 2⁻¹ ^ 11 := by gcongr _ * ?_; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) s1
    have sum := (hasSum_geometric_of_lt_one (r := 2 * 2⁻¹ ^ s) (by positivity) (by linarith)).mul_left (2⁻¹ ^ s)
    rw [← inj.tsum_eq fun K hK => by
      have : K ∈ Set.Iio (0 : ℤ) := by by_contra h; exact hK (if_neg h)
      exact ⟨(-1 - K).toNat, by have := Set.mem_Iio.1 this; simp only; omega⟩]
    refine le_trans (le_of_eq (tsum_congr fun j => ?_)) ((ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) sum.summable).ge.trans ?_)
    · rw [if_pos (by simp only [Set.mem_Iio]; omega), ← Qty.Honest.ofReal_two_zpow, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (s : ℝ) * (((-1 - (j : ℤ) : ℤ) : ℝ) * log 2) = (s * (j + 1) : ℕ) * -log 2 by push_cast; ring, exp_nat_mul, exp_neg, exp_log two_pos,
        show -(-1 - (j : ℤ) + 1) = (j : ℕ) by ring, zpow_natCast]
      ring
    · rw [sum.tsum_eq]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
  have e (K : ℤ) : ∑' n, pointMass L (Set.Iio 0) s (K, n) = (if K ∈ Set.Iio (0 : ℤ) then 2 ^ (-(K + 1)) * ENNReal.ofReal (exp (s * (K * log 2))) else 0) *
      mean L.tooth fun n => .ofReal (exp (s * (n * unit))) := by
    rw [← mean_mul, mean]
    refine tsum_congr fun n => ?_
    simp only [pointMass, point_unit, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    split_ifs
    · ring
    · simp
  rw [ENNReal.tsum_prod', tsum_congr e, ENNReal.tsum_mul_right, mean_tooth _ fun _ => (exp_pos _).le]
  refine (mul_le_mul_left geo _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  refine ENNReal.ofReal_le_ofReal (Qty.le_ru' ?_)
  have u1 : unit ≤ (Qty.lnHi : ℝ) / (3 * 2 ^ 37) := div_le_div_of_nonneg_right Qty.log_two_mem.2 (by norm_num)
  have t : ∀ n ∈ teeth L, n ≤ 3 * 2 ^ 37 := by unfold teeth; split_ifs <;> decide +kernel
  push_cast
  gcongr
  rw [List.map_map]
  refine List.sum_le_sum fun n hn => exp_le_ex (by push_cast; gcongr) ?_
  have a : (n : ℚ) ≤ 3 * 2 ^ 37 := by exact_mod_cast t n hn
  have b : (s : ℚ) ≤ 110 := by exact_mod_cast s2
  calc _ ≤ 110 * (3 * 2 ^ 37 * (Qty.lnHi / (3 * 2 ^ 37))) := by rw [Qty.lnHi]; gcongr
    _ ≤ _ := by rw [Qty.lnHi]; norm_num
theorem sum_from {I : Set ℤ} {n : ℕ} (hI : I ⊆ Set.Ici (n : ℤ)) {s : ℝ} (hs : s ≤ 0) : ∑' y, pointMass L I s y ≤ .ofReal (2⁻¹ ^ n * exp (s * (n * log 2))) := by
  have e : ENNReal.ofReal (2⁻¹ ^ n) = 2 ^ (-(n : ℤ)) := by rw [← Qty.Honest.ofReal_two_zpow, zpow_neg, zpow_natCast, inv_pow]
  rw [ENNReal.ofReal_mul (by positivity), e, ← Qty.Honest.tsum_halves, ← ENNReal.tsum_mul_right, ENNReal.tsum_prod',
    tsum_subtype (Set.Ici (n : ℤ)) fun K => (2 : ℝ≥0∞) ^ (-(K + 1)) * .ofReal (exp (s * (n * log 2)))]
  refine ENNReal.tsum_le_tsum fun K => ?_
  by_cases h : K ∈ I
  · rw [Set.indicator_of_mem (hI h), ← one_mul (_ * _), ← L.tooth.tsum_coe, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun J => ?_
    rw [pointMass, if_pos h, point_unit, mul_comm _ (L.tooth J), mul_assoc]
    have k : (n : ℝ) ≤ K := by exact_mod_cast Set.mem_Ici.1 (hI h)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) Qty.unit_pos.le
    have := mul_le_mul_of_nonneg_right k Qty.log_two_pos.le
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonpos_left (by linarith) hs))) _) _
  · simp [pointMass, h]

/-! ## One proposal -/
variable {ι : Type} [Fintype ι] {C : Finset ι} {e : ι → Option Entry} {c : Chal}
theorem mass_le (P : Proposal) {S A X : ℝ} (S0 : 0 ≤ S) (A0 : 0 ≤ A) (X0 : 0 ≤ X) (hS : ∑' y, pointMass L P.I (P.σ * P.s) y ≤ .ofReal S) (hA : P.scoresMass ≤ .ofReal A)
    (he : ∀ l ∈ C, ∃ x ∈ e l, Sized L c x) (hX : ∀ x, Sized L c x → turnedMass L c P.σ P.s x ≤ .ofReal X) :
    P.mass L C e c ≤ .ofReal (S * (A * exp (-(P.σ * P.s * (P.edge L * unit))) * X ^ #C)) := by
  rw [mul_right_comm A, ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul S0, ENNReal.ofReal_pow X0]
  refine mul_le_mul_left (mul_le_mul' (mul_le_mul' hS hA) (prod_le_pow_card _ _ _ fun l hl => ?_)) _
  obtain ⟨x, hx, s⟩ := he l hl
  rw [Option.mem_def.1 hx]
  exact hX x s
theorem lean_le {X : Box} (hX : Holds L X) {s : ℚ} (s0 : (0 : ℝ) ≤ s) (small : s * (X.t₁ : ℝ) < 1) :
    s * L.Ct - 257 / 2 * log (1 + s * L.t) + s ^ 2 * L.B ^ 2 / (2 * (1 + s * L.t)) + |(s : ℝ)| * 0.0012 ≤ leanUp X s ∧
    -s * L.Ct - 257 / 2 * log (1 + -s * L.t) + (-s) ^ 2 * L.B ^ 2 / (2 * (1 + -s * L.t)) + |-(s : ℝ)| * 0.0012 ≤ leanDown X s := by
  obtain ⟨⟨t0, t1⟩, ⟨c0, c1⟩, ⟨b0, b1⟩, -, z⟩ := hX
  have a0 := mul_le_mul_of_nonneg_left t0 s0
  have a1 := mul_le_mul_of_nonneg_left t1 s0
  have a2 := mul_nonneg s0 z
  have l1 := (one_sub_inv_le_log_of_pos (show 0 < 1 + (s : ℝ) * X.t₀ by linarith)).trans (log_le_log (by linarith) (show 1 + (s : ℝ) * X.t₀ ≤ 1 + s * L.t by linarith))
  have l2 := (one_sub_inv_le_log_of_pos (show 0 < 1 - (s : ℝ) * X.t₁ by linarith)).trans (log_le_log (by linarith) (show 1 - (s : ℝ) * X.t₁ ≤ 1 + -s * L.t by linarith))
  have q1 : s ^ 2 * L.B ^ 2 / (2 * (1 + s * L.t)) ≤ s ^ 2 * X.B ^ 2 / (2 * (1 + s * X.t₀)) := by gcongr
  have q2 : (-s) ^ 2 * L.B ^ 2 / (2 * (1 + -s * L.t)) ≤ s ^ 2 * X.B ^ 2 / (2 * (1 - s * X.t₁)) := by
    rw [neg_sq]; exact div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith)
  have p0 := mul_le_mul_of_nonneg_left c0 s0
  have p1 := mul_le_mul_of_nonneg_left c1 s0
  rw [abs_neg, abs_of_nonneg s0, leanUp, leanDown]
  push_cast
  constructor <;> linarith
theorem masses (hL : L ∈ lines) : (tilt L : ℝ) ≤ 110 ∧ ∀ h, L.Crew C h → (∀ l ∈ C, ∃ x ∈ e l, Sized L c x) →
    (∀ j, ∑' y, pointMass L (proposal L h j).I ((proposal L h j).σ * (proposal L h j).s) y ≠ ⊤) ∧ ∑ j, (proposal L h j).mass L C e c ≤ .ofReal (0.99 * 2⁻¹ ^ 63) := by
  have k := massChecked L hL
  simp only [massCheck, Qty.forceQ_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range' ..), -Nat.reducePow] at k
  set X : Box := ⟨tOf L Qty.lnLo, tOf L Qty.lnHi, ctLo L, ctHi L, lenOf L Qty.lnHi⟩
  have hX : Holds L X := ⟨t_mem L, Ct_mem hL, ⟨(lenOf_nonneg hL).trans (B_mem hL).1, (B_mem hL).2⟩, (ranges L hL).1.2.2.2.2.2.2.1.le, tOf_nonneg L⟩
  obtain ⟨⟨⟨⟨t11, t100⟩, ok1⟩, ok2⟩, k⟩ := k
  have t0 : (0 : ℝ) ≤ ((tilt L : ℕ) : ℚ) := by positivity
  have t100' : (tilt L : ℝ) ≤ 110 := by exact_mod_cast t100
  refine ⟨t100', fun h ⟨h1, hm, hT⟩ he => ?_⟩
  obtain ⟨x1, x2, k⟩ := k h (List.mem_range'_1.2 ⟨h1, by omega⟩)
  have k := (Rat.cast_le (K := ℝ)).2 k
  obtain ⟨g1, g2⟩ := lean_le hX t0 (by have := tHi_le hL; simp only [X, Rat.cast_natCast]; nlinarith [(tOf_nonneg L).trans ((t_mem L).1.trans (t_mem L).2)])
  have one1 (x) (hx : Sized L c x) := turnedMass_le hL hX (σ := 1) (.inl rfl) t0 ok1 hx
  have one2 (x) (hx : Sized L c x) := turnedMass_le hL hX (σ := -1) (.inr rfl) t0 ok2 hx
  have pos {σ : ℤ} (o : cheatOk L X σ (tilt L) = true) : (0 : ℝ) ≤ cheatUp L X σ (tilt L) := by
    refine Qty.le_ru' (Rat.cast_nonneg.2 (div_nonneg (List.sum_nonneg fun y hy => ?_) (by norm_num)))
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
    obtain ⟨o1, o2⟩ := of_decide_eq_true (List.all_eq_true.1 o n hn)
    have a : 0 ≤ ex _ := Rat.cast_nonneg.1 ((exp_pos _).le.trans (exp_le_ex le_rfl o1))
    have b : 0 ≤ ex _ := Rat.cast_nonneg.1 ((exp_pos _).le.trans (exp_le_ex le_rfl o2))
    have f0 : 0 ≤ front n := by unfold front; split_ifs <;> norm_num
    rw [shellUp]; split_ifs <;> positivity
  simp only [Rat.cast_natCast, Int.cast_one, Int.cast_neg] at one1 one2 g1 g2
  have s0 : ∑' y, pointMass L (Set.Iio 0) ((1 : ℤ) * tilt L) y ≤ .ofReal (lowUp' L (tilt L)) := by
    rw [Int.cast_one, one_mul]; exact sum_low (by exact_mod_cast t11) (by exact_mod_cast t100)
  have s1 := sum_from (L := L) (I := Set.Ici L.chain) (s := (-1 : ℤ) * tilt L) subset_rfl (by push_cast; linarith [(tilt L).cast_nonneg (α := ℝ)])
  have s2 := sum_from (L := L) (I := Set.Ico 0 L.chain) (n := 0) (s := (1 : ℤ) * 0) Set.Ico_subset_Ici_self (mul_zero _).le
  have low0 : (0 : ℝ) ≤ lowUp' L (tilt L) := by
    by_contra n
    have z := s0.trans_eq (ENNReal.ofReal_of_nonpos (not_le.1 n).le)
    obtain ⟨J, hJ⟩ := L.tooth.support_nonempty
    have := ENNReal.tsum_eq_zero.1 (le_zero_iff.1 z) (-1, J)
    rw [pointMass, if_pos (by simp)] at this
    exact mul_ne_zero (mul_ne_zero (by simp) hJ) (ENNReal.ofReal_pos.2 (exp_pos _)).ne' this
  have lean (s : ℝ) : leaningMass L s ^ h ≤ .ofReal (exp (s * L.Ct - 257 / 2 * log (1 + s * L.t) + s ^ 2 * L.B ^ 2 / (2 * (1 + s * L.t)) + |s| * 0.0012) ^ h) :=
    (ENNReal.ofReal_pow (exp_pos _).le _).ge
  have p0 := mass_le (proposal L h 0) low0 (by positivity) (pos (σ := 1) ok1) s0 (lean _) he one1
  have p1 := mass_le (proposal L h 1) (by positivity) (by positivity) (pos (σ := -1) ok2) s1 (lean _) he one2
  have p2 := mass_le (proposal L h 2) (A := h * 2⁻¹ ^ 77) (X := 1) (by positivity) (by positivity) zero_le_one s2
    (by rw [ENNReal.ofReal_mul h.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]; exact le_rfl) he fun x _ => (turnedMass_zero c 1 x).le.trans (by simp)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    exacts [ne_top_of_le_ne_top ENNReal.ofReal_ne_top s0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top s1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top s2]
  have n : #C = L.T' - h := by omega
  have t0 : (0 : ℝ) ≤ tilt L := (tilt L).cast_nonneg
  have u := Qty.unit_mem
  have v := Qty.Honest.units_near (L.level / 1000)
  have w := Qty.Honest.units_near 3.5
  have c1 := pos (σ := 1) ok1
  have c2 := pos (σ := -1) ok2
  rw [Fin.sum_univ_three]
  refine (add_le_add_three p0 p1 p2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), n]
  refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add_three ?_ ?_ ?_) (by push_cast at k; exact k))
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) low0
    rw [← exp_nat_mul, ← exp_add]
    refine exp_le_ex ?_ x1
    have q1 := mul_le_mul_of_nonneg_left g1 h.cast_nonneg
    have q2 := mul_le_mul_of_nonneg_left (show L.level / 1000 - 1 / 10 ^ 11 ≤ L.start * unit by rw [Row.start]; linarith) t0
    simp only [proposal, Matrix.cons_val_zero, Proposal.edge, if_pos]
    push_cast
    linarith
  · rw [mul_assoc, ← mul_assoc (exp _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    refine exp_le_ex ?_ x2
    have q1 := mul_le_mul_of_nonneg_left g2 h.cast_nonneg
    have q2 := mul_le_mul_of_nonneg_left (show (L.start + Row.window - 1) * unit ≤ L.level / 1000 + 3.5 by rw [Row.start, Row.window]; linarith) t0
    have q3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Qty.log_two_mem.1 L.chain.cast_nonneg) t0
    simp only [proposal, Matrix.cons_val_one, Matrix.cons_val_zero, Proposal.edge]
    push_cast
    linarith
  · simp [proposal]

end Glaze.Game.Joined.Heavy
