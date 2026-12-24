import ExactSeeds.Filter.Proof.Release
import ExactSeeds.Filter.Proof.Rows
import ExactSeeds.Witness.Game
import ExactSeeds.Witness.Sorting
import ExactSeeds.Proof.LinesBits
/-! # The premises are met, the game can be played and won, and conditions are needed -/
noncomputable section
namespace ExactSeeds.Filter.Witness
open Classical Finset ExactSeeds.Proof ExactSeeds.Witness Filter.Proof
open Common hiding law
open Online (Setting)
open LowerBounds.Exact (law Plain fixedHash)
open scoped BigOperators ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall

/-! ## Premises -/

/-- Each row has a typical function at its printed figures and a share of at least 0.9 of the keys. The rows with both holes fit the design's slots. -/
theorem rows_met : ∀ P ∈ table, (∃ H, Typical design P.row (2 ^ P.logLambda) (2 ^ P.logDelta) H) ∧ 0.9 ≤ P.row.share ∧
    (P.row.both → ∀ f carry, Fit ⟨design, f, carry⟩ P.row) := fun P hP => by
  have d : design.delta < 1 := delta_small.trans_lt (by norm_num)
  have small : 0.9 ≤ P.share ∧ P.row.r ≤ 196 := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨?_, small.1.trans (keyRows P hP).2.1, fun b f carry => ⟨b, small.2, d, by simpa only [b, if_true] using (tailRows P hP).2.2.1⟩⟩
  obtain ⟨D, h1, h2⟩ : ∃ D : Finset Bytes, (∀ c : Seed, List.ofFn c ∈ D) ∧ ∀ (mu : Dig) (w1 : Tops), List.ofFn mu ++ w1Encode w1 ∈ D :=
    ⟨((Set.finite_range fun c : Seed => List.ofFn c).union (Set.finite_range fun z : Dig × Tops => List.ofFn z.1 ++ w1Encode z.2)).toFinset,
      fun c => (Set.Finite.mem_toFinset _).2 (.inl ⟨c, rfl⟩), fun m a => (Set.Finite.mem_toFinset _).2 (.inr ⟨(m, a), rfl⟩)⟩
  have := randomTypical design P.row _ _ D (fun _ => 0) d (tailRows P hP).1 h1 h2
  by_contra n
  rw [Set.eq_univ_of_forall fun T => show _ ∈ {T | _} from fun c => n ⟨_, c⟩, ← mean_ind_set] at this
  simp only [Set.mem_univ, ind_true, mean_const, ENNReal.one_le_inv] at this
  exact absurd this (not_le.2 (one_lt_pow₀ ENNReal.one_lt_two (pow_ne_zero _ two_ne_zero)))
/-- For each low part there are flags and payloads as the drop bit needs them. -/
theorem drop_met (w : Vec 6 Fq) : ∃ (φ : ExactSeeds.Sorter.Row) (pay : ℕ → ExactSeeds.Sorter.Row), (∀ i : Fin (6 * 256), φ i = 1 ↔ kindW (w i) ≠ .far) ∧
    ∀ i : Fin (6 * 256), kindW (w i) ≠ .far → ExactSeeds.Sorter.value (pay i) = distW (w i) + 512 ∧ (pay i 10 = 1 → pay i 9 = 0) := by
  refine ⟨fun i => bitOf (∃ h : i < 6 * 256, kindW (w ⟨i, h⟩) ≠ .far), fun i j => if h : i < 6 * 256 then
    if j < 9 then Lines.bit (distW (w ⟨i, h⟩) + 512).toNat j else if j = 10 then bitOf (distW (w ⟨i, h⟩) < 0) else 0 else 0,
    fun i => bitOf_eq_one.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩, fun i n => ⟨?_, fun _ => by simp⟩⟩
  have e : Lines.num 9 (fun j => if j < 9 then Lines.bit (distW (w i) + 512).toNat j else if j = 10 then bitOf (distW (w i) < 0) else 0) =
      (distW (w i) + 512).toNat % 2 ^ 9 := (sum_congr rfl fun j hj => by simp only [if_pos (mem_range.1 hj)]).trans (num_bit 9 _)
  rw [Ne, kindW_far] at n
  have := kappa_range (w i)
  simp only [value_eq_spot, Lines.spot, dif_pos i.2, Fin.eta]
  rw [e]
  simp only [bitOf]
  have d := distW_cases (w i)
  generalize distW (w i) = z at d ⊢
  generalize kappa (w i) = y at d n this
  by_cases c : z < 0 <;> simp [c, ZMod.val_one] <;> omega

/-! ## The game -/

/-- A forger that finds a short key wins both games surely, with no attempt. -/
theorem solver_wins (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (ρ : Row) (strong : Bool) :
    let B : Forger (.plain H e) S := fun pk => pure ([], zeroSig H pk.1 (someKey pk) [])
    Within _ S B 0 0 ∧ (World.plain H e).Pr (game _ S ρ strong B) = 1 := by
  refine ⟨fun _ => ⟨trivial, trivial⟩, (game_eq H e S ρ _ strong).trans ?_⟩
  rw [← ENNReal.toReal_one]
  refine congrArg _ ((congrArg _ (funext fun rho => (mean_congr _ fun s hs => ?_).trans (mean_const _ 1))).trans (mean_const _ 1))
  have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image (e rho) s' = image (e rho) s := ⟨s, Stock.key_short (support_given_subset hs), rfl⟩
  have k := zeroSig_accepts H (rho, e rho) [] h.choose_spec.1.1 h.choose_spec.1.2
  rw [h.choose_spec.2, ← show someKey ((rho, e rho), image (e rho) s) = h.choose from dif_pos h] at k
  refine (Detach.val_ret ..).trans ?_
  rw [score, Last.wins, Last.verdict, k, LowerBounds.Exact.law_pure, mean_pure]
  exact ind_pos (by cases strong <;> simp [Last.fresh])
/-- The nonce 0 lies in `Y'`, is kept at the design's slots, and its view is accepted under every hash and short key. -/
theorem zero_signs (H : Bytes → Out) (f : ℕ) (carry : Bool) {r : ℕ} (hr : r ≤ 196) (A : Mat) {s : Pair} (k2 : size s.2 ≤ 4) (mu : Bytes) (n : Named f) (m : Gate) :
    0 ∈ (short r 5).support ∧ Kept design.low r (A.app (modq 0)) ∧ (keyView ⟨design, f, carry⟩ n H A s mu ((0, A.app (modq 0)), m)).sig ≠ none := by
  refine ⟨(PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => ⟨524287 - r, by omega⟩, PMF.mem_support_uniformOfFintype _, funext fun i => by simp; omega⟩, ?_, ?_⟩
  · rw [app_modq_zero]
    exact ⟨fun k h => hole_near (by omega) h kindW_zero, fun k h => Kind.noConfusion (kindW_zero.symm.trans h), leakW_zero 0 ▸ (clear_far ..).1⟩
  · refine acc_viewOn.2 ?_
    simp only [app_modq_zero, leakW_zero, leakY_zero, tops_zero]
    refine ⟨fun _ => by simp [Refused], ⟨clear_far .., clear_far ..⟩, ?_⟩
    rw [Few, filter_false_of_mem fun k _ => ?_]; · simp
    have b1 := abs_le.1 (Common.Regularity.abs_scale_low (H (LowerBounds.Exact.ctAt H mu 0)) (image A s) k)
    have b2 := abs_le.1 (abs_shift (H (LowerBounds.Exact.ctAt H mu 0)) k2 k)
    simp only [Hints, One.lowPart, One.shiftW, LowerBounds.Exact.cAt, Pi.zero_apply, kappa_zero, if_true, G]
    omega

/-- One attempt with all steps in order releases a signature with a positive chance, under every hash, matrix and short key. -/
theorem once_releases (H : Bytes → Out) (f : ℕ) (carry : Bool) {ρ : Row} (hr : ρ.r ≤ 196) (a : Rho × Mat) {s : Pair} (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
    (msg : Bytes) (n : Named f) : ∃ σ, some σ ∈ (law (Prod.fst <$> (once f msg n).serve (host ⟨design, f, carry⟩ ρ a.2 (fun y => call y) (fun y => pure (keptOf y))
      fun y msg n => do plain (fixedHash H) ⟨design, f, carry⟩ a.2 s (← digest (fixedHash H) (.of a (image a.2 s)) msg) n y) ⟨[], []⟩)).support := by
  obtain ⟨h0, h1, h2⟩ := zero_signs H f carry hr a.2 k2 (LowerBounds.Exact.muOf H a (image a.2 s) msg) n 0
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h2
  refine ⟨σ, (tie H ⟨design, f, carry⟩ ρ a s n k1 k2).2 msg ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨0, h0, ?_⟩⟩
  rw [if_pos h1, LowerBounds.Exact.law_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, ?_, hσ⟩
  change _ ∈ (law (plain (fixedHash H) ⟨design, f, carry⟩ a.2 s (LowerBounds.Exact.muOf H a (image a.2 s) msg) n 0)).support
  rw [law_plain]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩

/-! ## Controls -/

/-- At a false shift of -196, the half of the hole below the cut passes. No attack by a lie is written. -/
theorem false_shift : x 40 (-196) = 40 ∧ ∀ a ∈ Icc (-40 : ℤ) (-1), 196 < |a + -196| := by decide
/-- At radius 0 the bit of a slot misses the lone point under one name, and at radius 64 it misses a value of the hole under the other. -/
theorem radius_needed : (ExactSeeds.Sorter.value (onesAt [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]) = -1 + 512 ∧ slotBit 0 1 (onesAt [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]) = 0) ∧
    ExactSeeds.Sorter.value (onesAt [6, 9]) = 63 + 512 ∧ slotBit 64 1 (onesAt [6, 9]) = 0 :=
  ⟨⟨by decide, by simp [slotBit, bitOf, onesAt]⟩, by decide, by simp [slotBit, highZero, onesAt, show (1 + 1 : Lines.Bit) = 0 from rfl]⟩
/-- With no term in the first slot, a part that overflows has all marks 0. -/
theorem first_mark_needed (T : ExactSeeds.Sorter.Layout) (φ) (h : T.ok φ = 0) (j : ℕ) (v : Fp) : plainMark T φ false j v = 0 := by
  simp [plainMark, (overflow T φ (fun _ => 0) h j).1]
/-- The row at radius 40. -/
def row40 : Row := ⟨40, 0.78, 0.0498, 85638, true⟩
/-- `OneCoefficient` needs the cap: a polynomial of fours passes the bound for `g(e) = cosh(t e)`. -/
theorem cap_needed : ¬ ∀ (s : Vec 1 ℤ) (i : Fin (1 * 256)) (g : ℤ → ℝ), (∀ k, |s k| ≤ 4) → (∀ e, 0 ≤ g e) → 𝔼 c ∈ Ball, g (scale c s i) ≤ row40.bound g := fun h => by
  have K := KeyCert.holds k40_ok (ρ := row40) (by norm_num [row40, k40]) (by norm_num [row40, k40])
  have := h (fun _ => 4) 0 (fun e => Real.cosh (row40.t * e)) (fun _ => by norm_num) fun _ => (Real.cosh_pos _).le
  have four (k) : Real.cosh (row40.t * turn (fun _ => 4 : Vec 1 ℤ) 0 k) = Real.cosh (row40.t * (4 : ℕ)) := by
    rw [← cosh_abs_int, show (turn (fun _ => 4 : Vec 1 ℤ) 0 k).natAbs = 4 by unfold turn; split_ifs <;> rfl]
  have c0 : 0 < Nat.choose 256 49 := Nat.choose_pos (by decide)
  have pk : row40.peak (fun e => Real.cosh (row40.t * e)) ≤ 1 := sup'_le _ _ fun e _ => by
    rw [div_le_one (by positivity)]; push_cast; rw [mul_neg, Real.cosh_neg, two_mul]
  simp only [scale_eq] at this
  rw [expect_eq_sum_div_card, sum_cosh, card_Ball, sum_congr rfl fun S hS => by
    rw [prod_congr rfl fun k _ => four k, prod_const, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← mul_assoc, mul_comm (2 ^ 49 : ℝ), mul_div_cancel_left₀ _ (mul_pos (Nat.cast_pos.2 c0) (pow_pos two_pos _)).ne',
    Row.bound] at this
  have lo : (11 : ℝ) ≤ Real.cosh (row40.t * (4 : ℕ)) := by have := K.lo 4; norm_num [k40] at this ⊢; linarith
  have C : (2 ^ 170 : ℝ) ≤ Nat.choose 256 49 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; exact_mod_cast (show 2 ^ 170 ≤ Nat.descFactorial 256 49 / Nat.factorial 49 by decide +kernel)
  have P : (2 : ℝ) ^ ((row40.cap : ℝ) / 1024) ≤ 2 ^ 84 := cap_le (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by decide))
  have s := K.s
  generalize (Nat.choose 256 49 : ℝ) = N at C this
  refine absurd ((pow_le_pow_left₀ (by norm_num) lo 49).trans (this.trans (b := _) (c := 1 * 2 ^ 84 * (0.0498 ^ 49)⁻¹ * (2 ^ 170)⁻¹ * (0.4689 / 3.4)) ?_)) (by norm_num)
  have s' : (3.4 : ℝ) ≤ √row40.variance := le_trans (by norm_num [k40]) s
  change _ * _ * ((0.0498 : ℝ) ^ 49)⁻¹ * _ * _ ≤ _
  have n0 : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos two_pos _) C
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul pk P (Real.rpow_nonneg zero_le_two _) zero_le_one) (by norm_num))
    (inv_anti₀ (pow_pos two_pos _) C) (inv_pos.2 n0).le (by norm_num)) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) s')
    (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by norm_num)
/-- Not every function is typical: one that always gives the same challenge meets a key that passes the test and is aligned with it. -/
theorem not_all_typical : ∃ H, ¬ Typical design row40 (2 ^ (-68.3 : ℝ)) (2 ^ (-67.6 : ℝ)) H := by
  obtain ⟨c, hc⟩ := Ball_nonempty
  obtain ⟨o, rfl⟩ := ball_reached hc
  obtain ⟨h1, h2⟩ := mem_Ball.1 hc
  generalize hz : sampleInBall o = c at h1 h2
  have K := KeyCert.holds k40_ok (ρ := row40) (by norm_num [row40, k40]) (by norm_num [row40, k40])
  have w0 : row40.weight 0 = 72 := congrArg (·.getD 0 0) K.weights
  have w4 : row40.weight 4 = 662 := congrArg (·.getD 4 0) K.weights
  let v : Vec 5 ℤ := fun i => if i.divNat = 0 then (if i.modNat ≤ 0 then 4 * c (-i.modNat) else -(4 * c (-i.modNat))) else 0
  have av (j k) : (v (finProdFinEquiv (j, k))).natAbs = if j = 0 ∧ c (-k) ≠ 0 then 4 else 0 := by
    simp only [v, Common.Regularity.Ring.divNat_pair, Common.Regularity.Ring.modNat_pair]
    rcases h1 (-k) with g | g | g <;> split_ifs <;> simp_all
  have zero {n : ℕ} (j : Fin n) : row40.Meets (0 : Vec n ℤ) j := ⟨fun _ => by simp, by simp only [Pi.zero_apply, Int.natAbs_zero, w0, sum_const, card_univ, Fintype.card_fin]; decide⟩
  have pass : row40.Passes (v, 0) := by
    refine ⟨fun j => ⟨fun k => by rw [← Int.natCast_natAbs, av]; split_ifs <;> norm_num, ?_⟩, size_of_abs fun _ => by simp, fun _ => zero⟩
    refine (sum_le_sum (g := fun k => 72 + if c (-k) ≠ 0 then 590 else 0) fun k _ => ?_).trans ?_
    · rw [av]; split_ifs <;> simp_all
    · rw [sum_add_distrib, show ∑ k, (if c (-k) ≠ 0 then 590 else 0) = _ from Equiv.sum_comp (Equiv.neg _) fun k => if c k ≠ 0 then 590 else 0,
        ← sum_filter, sum_const, sum_const, h2, card_univ, Fintype.card_fin]
      decide
  refine ⟨fun _ => o, fun typ => absurd (typ _ pass 0).2 (not_le.2 ?_)⟩
  have d : design.delta < 1 := delta_small.trans_lt (by norm_num)
  have e : scale c v 0 = 196 := by
    rw [scale_eq, sum_congr rfl (g := fun k => if c k ≠ 0 then 4 else 0) fun k _ => ?_, ← sum_filter, sum_const, h2]; · rfl
    have t : turn v 0 k = 4 * c k := by
      simp only [turn, v, Common.Regularity.Ring.divNat_pair, Common.Regularity.Ring.modNat_pair, show (0 : Fin (5 * 256)).modNat = 0 from rfl, show (0 : Fin (5 * 256)).divNat = 0 from rfl,
        if_true, zero_sub, neg_neg]
      split_ifs <;> simp
    rw [t]; rcases h1 k with g | g | g <;> simp [g]
  simp only [challenge, hz, expect_const univ_nonempty]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (XW_nonneg d _ _ _))
  have : (40 : ℤ) ≤ ∑ i, x 40 (-scale c v i) := le_trans (by rw [e]; decide) (single_le_sum (f := fun i => x 40 (-scale c v i)) (fun _ _ => x_nonneg _ _) (mem_univ 0))
  refine lt_of_lt_of_le ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two (show (-67.6 : ℝ) < -(20 : ℕ) by norm_num)).trans_le ?_)
    (div_le_div₀ (Int.cast_nonneg ((by norm_num : (0 : ℤ) ≤ 40).trans this)) (Int.cast_le.2 this) (mul_pos (by norm_num) (sub_pos.2 d))
      (mul_le_of_le_one_right (by norm_num) (sub_le_self _ designDelta.1)))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
end ExactSeeds.Filter.Witness
