import Ml87.Glaze.Groups.Proof.Heavy.Join
import Ml87.Glaze.Centred.Game.Proof.Heavy.Top
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
-- A copy of `Ml87.Glaze.Joined.Proof.Heavy.Control` for keys on small groups.
/-! # A plain draw does not cover the weights -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Qty.Honest Check
set_option exponentiation.threshold 600
variable {L : Line}

/-- Two entries of the last row of the matrix point against the pad, but not so far that the cut leaves its range. -/
def Against (ω : Rotation.spec.Word) : Prop := -4233119766937 ≤ 3 * Rotation.spec.computed ω 256 0 + 4 * Rotation.spec.computed ω 256 1 ∧
  3 * Rotation.spec.computed ω 256 0 + 4 * Rotation.spec.computed ω 256 1 ≤ -1006053139415
theorem against_ge : .ofReal (2.9 / 10 ^ 4) ≤ mean (twisting .spec) fun w => ind (Against w.1.word) := by
  have := projLaw_prob 256 1
  have one := Game.Heavy.against_ge specNearHaar
  simp only [Rotation.twist, mean_bind', mean_pure', Game.Heavy.Against, mean_const] at one
  let a : Vec 257 := WithLp.toLp 2 fun t => if t = 0 then 0.6 else if t = 1 then 0.8 else 0
  let k : Vec 257 := EuclideanSpace.single 256 (-1)
  have two (f : Fin 257 → ℝ) : ∑ t, f t * a t = f 0 * 0.6 + f 1 * 0.8 := by
    rw [← sum_subset (subset_univ {0, 1}) fun t _ h => by
      simp only [mem_insert, mem_singleton, not_or] at h
      simp [a, h.1, h.2], sum_pair (by decide)]
    simp [a]
  have na : ‖a‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp only [sq, two]
    simp [a]; norm_num
  have nk : ‖k‖ = 1 := by simp [k]
  have ip (ω) : ⟪k, Rotation.spec.mean ω a⟫ = -(3 * Rotation.spec.computed ω 256 0 + 4 * Rotation.spec.computed ω 256 1 : ℤ) / (5 * 2 ^ 40) := by
    rw [EuclideanSpace.inner_single_left]
    simp only [Rotation.mean, two, map_neg, map_one]
    push_cast; ring
  have far : mean Rotation.spec.law (fun ω => ind (0.77 ≤ ⟪k, Rotation.spec.mean ω a⟫)) ≤ .ofReal (1 / 10 ^ 5) := by
    refine (mean_ind ..).trans_le ((specNearHaar.tails k a nk na _).trans ?_)
    have p : projLaw 256 1 (Set.Ici (0.77 - 2.1 / 10 ^ 5)) ≤ .ofReal (1 / 10 ^ 6) := (Qty.projLaw_Ici_le (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by
      have := Qty.dens_le
      have e : (1 - (0.77 - 2.1 / 10 ^ 5) ^ 2 : ℝ) ^ 128 ≤ (1 / 2) ^ 128 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [div_le_iff₀ (by norm_num)]
      exact (mul_le_mul this e (by norm_num) (by norm_num)).trans (by norm_num)))
    have q {x : ℝ} (h : x ≤ -21) : (2 : ℝ≥0∞) ^ x ≤ .ofReal (1 / 2 ^ 21) := by
      refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq ?_
      rw [ENNReal.rpow_neg, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat]
    refine (add_le_add (mul_le_mul' (add_le_add_right (q (by norm_num)) _) p) (q (by norm_num))).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  simp only [twisting, turning, mean_bind', mean_pure', mean_const]
  rw [← ENNReal.add_le_add_iff_right (a := .ofReal (1 / 10 ^ 5)) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  refine le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) (one.trans (le_trans ?_ (add_le_add_right far _)))
  rw [← mean_add]
  refine mean_mono _ fun ω _ => ?_
  by_cases c : 0.77 ≤ ⟪k, Rotation.spec.mean ω a⟫
  · rw [ind_pos c]; exact (ind_le_one _).trans le_add_self
  · refine le_add_right (ind_mono fun h => ⟨?_, h.2⟩)
    rw [ip, not_le, div_lt_iff₀ (by norm_num)] at c
    generalize 3 * Rotation.spec.computed ω 256 0 + 4 * Rotation.spec.computed ω 256 1 = X at *
    have : (-4233119766938 : ℝ) < X := by linarith
    exact_mod_cast this

/-- An entry with no key part and a direction on two places. -/
def flatEntry : Entry := ⟨0, fun t => if t = 0 then 2460 else if t = 1 then 3280 else 0, 1, 0, 0⟩
theorem flat_sum (f : Fin 257 → ℤ) : ∑ t, f t * flatEntry.a t = f 0 * 2460 + f 1 * 3280 := Game.Heavy.flat_sum f
theorem flat_facts (b : L.b = 45058) (n : L.N₁ = 1117152) (c : Chal) {w : Twist .spec} (h : Against w.1.word) : flatEntry.InRange L w c ∧ flatEntry.top L w c ≤ -263800 := by
  have z : polyMul (selfAdjoint flatEntry.κ) c = 0 := funext fun k => by simp [polyMul, selfAdjoint, flatEntry]
  have r : flatEntry.room L c = 45058 * 45058 := by simp [Entry.room, z, b]
  have t : flatEntry.top L w c = (45058 * (w.1.rounded 256 0 * 2460 + w.1.rounded 256 1 * 3280) + 2 ^ 19) / 2 ^ 20 := by
    simp only [Entry.top, flat_sum]
    rw [Fin.sum_univ_castSucc (n := 256)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, z, r, Int.sqrt_eq, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
    rfl
  have c0 := (w.1.coins 256 0).2
  have c1 := (w.1.coins 256 1).2
  obtain ⟨h1, h2⟩ := h
  have both : -1117152 ≤ flatEntry.top L w c ∧ flatEntry.top L w c ≤ -263800 := by
    rw [t, Turn.rounded, Turn.rounded]
    omega
  refine ⟨⟨fun t => ?_, ⟨le_rfl, by decide⟩, ?_, by rw [r]; norm_num, abs_le.2 ⟨n ▸ both.1, by omega⟩⟩, both.2⟩
  · simp only [flatEntry, Pi.zero_apply, abs_zero]; split_ifs <;> norm_num
  · simp only [sq, flat_sum]; simp [flatEntry]

theorem lack_ge (hL : L ∈ lines) (comb : L.comb = 128) (lean : leanDown ⟨tOf L Qty.lnLo, tOf L Qty.lnHi, ctLo L, ctHi L, lenOf L Qty.lnHi⟩ 8 ≤ 1) {hi : ℤ} (h : L.start - hi ≤ -285000000000) (lo : ℤ) :
    .ofReal 0.5 * 128⁻¹ ≤ ∑' v, lack L 1 hi lo v := by
  have low : ∑' n, uncut L 1 n * ind (¬ -280000000000 ≤ n) ≤ .ofReal 0.5 := by
    have u := unit_near
    have g := (lean_le (s := 8) ⟨t_mem L, Ct_mem hL, ⟨(lenOf_nonneg hL).trans (B_mem hL).1, (B_mem hL).2⟩, (ranges L hL).1.2.2.2.2.2.2.1.le, tOf_nonneg L⟩
      (by norm_num) (by have := tHi_le hL; push_cast; linarith)).2.trans ((Rat.cast_le (K := ℝ)).2 lean)
    have m := (under_added hL (h := 1) (by norm_num) (s := -8) (by norm_num)).2
    refine (ENNReal.tsum_le_tsum (g := fun n => .ofReal (exp (-3.7)) * (uncut L 1 n * weigh (-8) n)) fun n => ?_).trans ?_
    · rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      by_cases c : -280000000000 ≤ n
      · rw [ind_neg (not_not.2 c)]; exact zero_le
      · have : (n : ℝ) ≤ -280000000000 := by exact_mod_cast (not_le.1 c).le
        rw [ind_pos c, weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        exact ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith [u.1]))
    · have two : ENNReal.ofReal 9.5 * 2⁻¹ ^ 215 ≤ 1 := by
        rw [Game.Heavy.small_eq, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_one.2 (by norm_num)
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (m.trans (mul_le_mul_right (add_le_add (Game.Heavy.some_le_one _) two) _)) _).trans ?_
      rw [pow_one, leaningMass, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, one_add_one_eq_two, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : exp (-2 : ℝ) ≤ 0.25 := by rw [exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)])
      push_cast at g
      linarith [exp_le_exp.2 (show -3.7 + (-8 * L.Ct - 257 / 2 * log (1 + -8 * L.t) + (-8) ^ 2 * L.B ^ 2 / (2 * (1 + -8 * L.t)) + |(-8 : ℝ)| * 0.0012) ≤ -2 by linarith)]
  have high : .ofReal 0.5 ≤ ∑' n, uncut L 1 n * ind (-280000000000 ≤ n) := by
    rw [← ENNReal.add_le_add_iff_right (a := .ofReal 0.5) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (0.5 + 0.5 : ℝ) = 1 by norm_num, ENNReal.ofReal_one]
    have all := mean_ind_add_not ((freeSum L (chiLaw 257) 1).map (·.1)) fun n => -280000000000 ≤ n
    exact all.ge.trans (add_le_add_right low _)
  have tooth : L.tooth 410067074096 = 128⁻¹ := by
    have := mean_tooth (L := L) (fun n => if n = 410067074096 then 1 else 0) fun n => by split_ifs <;> norm_num
    rw [mean, tsum_eq_single 410067074096 fun n hn => by simp [hn], teeth, if_neg (show ¬ L.comb = 64 by rw [comb]; decide)] at this
    simpa [combIntegers, ENNReal.ofReal_inv_of_pos] using this
  refine (mul_le_mul_left high _).trans ?_
  rw [← ENNReal.tsum_mul_right, ← (Equiv.addRight (2249786320 : ℤ)).tsum_eq]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases c : -280000000000 ≤ Equiv.addRight (2249786320 : ℤ) v
  · rw [ind_pos c, mul_one, lack, if_pos (by simp only [Equiv.coe_addRight] at c; omega), terms_points]
    refine le_add_right (le_add_right (le_trans (le_of_eq ?_) (ENNReal.le_tsum (-1, 410067074096))))
    rw [pointMass, if_pos (by simp), tooth, mul_comm]
    simp [point]
  · rw [ind_neg c, mul_zero, zero_mul]; exact zero_le

theorem plainFails : PlainFails := fun L hL num Z z h => by
  obtain ⟨T, F, M, N, m₀, m₁, sl, comb, b, n, C₀, start, lean⟩ := (by decide +kernel : ∀ L ∈ lines, L.number = 149 → L.T' = 17 ∧ L.fewest = 1 ∧ L.m = 9 ∧ L.N = 25 ∧ L.m₀ = 33 ∧ L.m₁ = 173 ∧
    L.slack = 1417000000 ∧ L.comb = 128 ∧ L.follow.b = 45058 ∧ L.follow.N₁ = 1117152 ∧ L.follow.C = 44612314789 ∧ L.follow.level = 1886261390147 ∧
    leanDown ⟨tOf L Qty.lnLo, tOf L Qty.lnHi, ctLo L, ctHi L, lenOf L Qty.lnHi⟩ 8 ≤ 1) L hL num
  rw [← b_eq hL] at b; rw [← N₁_eq hL] at n; rw [← C_eq hL] at C₀; rw [← start_eq hL] at start
  obtain ⟨c, fit⟩ := Prem.exists_fit
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Party L.toRow))) (n := 16) (by rw [card_univ, Fintype.card_fin, N]; norm_num)
  obtain ⟨spill, cover, sum⟩ := h.2 C 1 (fun _ => some flatEntry) c ⟨F.le, by omega, by omega⟩ fit
  set p := mean (tossed (Party L.toRow) .spec) fun ω => ind (∀ l ∈ C, Against (ω l).1.word) with hp
  have p0 : .ofReal ((2.9 / 10 ^ 4) ^ 16) ≤ p := by
    have e (ω : Party L.toRow → Twist .spec) : ind (∀ l ∈ C, Against (ω l).1.word) = ∏ l, ind (l ∈ C → Against (ω l).1.word) := by
      by_cases a : ∀ l ∈ C, Against (ω l).1.word
      · rw [ind_pos a, prod_eq_one fun l _ => ind_pos (a l)]
      · obtain ⟨l, hl⟩ := not_forall.1 a
        rw [ind_neg a, prod_eq_zero (mem_univ l) (ind_neg hl)]
    simp only [hp, mean, e, tossed, indep_apply, ← prod_mul_distrib]
    rw [Subgaussian.tsum_pi (B := fun _ => Twist .spec) fun l w => twisting .spec w * ind (l ∈ C → Against w.1.word), ENNReal.ofReal_pow (by norm_num), ← hC,
      ← prod_const, ← Fintype.prod_ite_mem]
    refine prod_le_prod' fun l _ => ?_
    split_ifs with m
    · simp only [m, forall_const]; exact against_ge
    · simp only [m, false_imp_iff, ind_true, mul_one, PMF.tsum_coe, le_refl]
  have left : .ofReal 0.5 * 128⁻¹ * p ≤ ∑' x, weight L C (fun _ => some flatEntry) c 1 x * ind (∀ l ∈ C, Against (x.1 l).1.word) := by
    rw [hp, ← mean_mul, mean, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun ω => ?_
    simp only [weight, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, mul_assoc (tossed _ _ ω)]
    refine mul_le_mul_right ?_ _
    by_cases a : ∀ l ∈ C, Against (ω l).1.word
    swap; · simp only [ind_neg a, mul_zero, le_refl]
    have pr : Provable L C (fun _ => some flatEntry) ω c := fun l m => ⟨_, rfl, (flat_facts b n c (a l m)).1⟩
    simp only [if_pos pr]
    refine mul_le_mul_left (lack_ge hL comb lean ?_ _) _
    have : #C • (136000000000 : ℤ) ≤ ∑ l ∈ C, utmost L c 1 flatEntry (ω l) := card_nsmul_le_sum _ _ _ fun l m => by
      have s : flatEntry.shell (ω l) < 63 := Qty.shell_lt ..
      obtain ⟨-, e1, e2⟩ := ends_int s
      have r : (15066 : ℤ) ≤ highEnd (flatEntry.shell (ω l)) := by
        rw [(Qty.tables _ s).2]
        exact_mod_cast (by decide +kernel : ∀ s < 63, 15066 ≤ highTable.getD s 0) _ s
      have t := (flat_facts b n c (a l m)).2
      rw [utmost, if_pos rfl]
      refine le_trans ?_ (add_le_add_left (le_csSup ((Set.finite_Icc ..).image _).bddAbove ⟨_, ⟨e1, le_rfl⟩, rfl⟩) _)
      simp only [Entry.score, m₀, m₁, C₀, sl, Nat.cast_ofNat]
      nlinarith [mul_nonneg (sub_nonneg.2 r) (sub_nonneg.2 t), mul_nonneg (sub_nonneg.2 r) (sub_nonneg.2 e2)]
    rw [sum_utmost C _ c (fun _ _ => rfl) (.inl rfl), if_pos rfl, hC] at this
    simp only [nsmul_eq_mul] at this
    omega
  have right : ∑' x, sampler L 0 C (fun _ => some flatEntry) c 1 x * ind (∀ l ∈ C, Against (x.1 l).1.word) = p := by
    show mean (sampler L 0 C (fun _ => some flatEntry) c 1) _ = _
    simp only [sampler, Game.Heavy.loop, mean_bind', mean_pure', mean_const, hp]
  have all : .ofReal 0.5 * 128⁻¹ * p ≤ .ofReal 0.001 * p + .ofReal (2⁻¹ ^ 200) := by
    refine left.trans ((ENNReal.tsum_le_tsum fun x => (mul_le_mul_left (cover x) _).trans ((add_mul ..).trans_le
      (add_le_add (mul_assoc ..).le (mul_le_of_le_one_right' (ind_le_one _))))).trans ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, right]
    exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num at z ⊢; linarith)) _) sum
  rw [← ENNReal.ofReal_ofNat 128, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    show (0.5 * 128⁻¹ : ℝ) = 0.001 + 0.00290625 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul,
    ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ind_ne_top _ _))] at all
  have := (mul_le_mul_right p0 _).trans all
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  norm_num at this

end Glaze.Game.Joined.Heavy
