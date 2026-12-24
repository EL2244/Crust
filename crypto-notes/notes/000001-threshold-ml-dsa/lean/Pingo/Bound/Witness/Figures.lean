import Pingo.Bound.Main

/-! # Pingo: the figures at the rows, and controls

The terms of each row at the caps meet the premises of the claims on figures. Controls show that the figures cannot be
narrowed much, that the loss needs its premises at every choice of orders, and that the additive terms lead the bound. -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Bound.Witness
open Real Finset
open Glaze.Terms (bits es)
open Glaze.Proof
open Pingo.Bound.Proof
open Pingo.Scores (cutFactor)
open Pingo.Coin (Row rows eps)

/-- Key generation among the parties of a row, with `2¹⁰` runs and no advantage. -/
def keysOf (ρ : Row) : Keys := ⟨ρ.N, ρ.f, 2 ^ 10, 0, 0⟩

/-- The terms of a row at the caps, with `Q_a (Z - 1) = z`, masks whose squared shifts are `w` times those of Table 2, `q` calls,
orders `a` and `b`, and two advantages of `x/2` each. -/
def capTerms (ρ : Row) (z w : ℝ) (q : ℕ) (a b x : ℝ) : Terms where
  T := ρ.T
  f := ρ.f
  active := ρ.active
  Qh := q
  Qn := 2 ^ 64
  Qp := 2 ^ 62
  Qa := 2 ^ 72
  Qs := 2 ^ 64
  R := 2 ^ 10
  Z := 1 + z / 2 ^ 72
  J := Masks.J
  sBlock := w * sBlock ρ
  sPool := w * sPool ρ
  onceK := (keysOf ρ).once q
  runK := (keysOf ρ).run q
  ηK := 1 + bits 14
  ΛK := bits 66
  α₁ := a
  α' := b
  advK := x / 2
  advST := x / 2

lemma cap_lack (ρ z w q a b x) : ((capTerms ρ z w q a b x).Qa : ℝ) * ((capTerms ρ z w q a b x).Z - 1) = z := by
  simp only [capTerms]; push_cast; ring

lemma sBlock_nonneg (ρ : Row) : 0 ≤ sBlock ρ := by
  have : 0 ≤ proofSum := by rw [proofSum_eq]; norm_num
  exact div_nonneg (le_max_of_le_left (by positivity)) (by positivity)

lemma sPool_nonneg (ρ : Row) : 0 ≤ sPool ρ := by
  have := kappaSum_nonneg ρ
  exact div_nonneg (mul_nonneg (by positivity) (le_max_of_le_left (by positivity))) (by positivity)

lemma row_sizes : ∀ ρ ∈ rows, ρ.T ≤ 17 ∧ ρ.active ≤ ρ.T ∧ ρ.f ≤ 8 ∧ ρ.N ≤ 25 := by decide

lemma cap_onRow {ρ : Row} (h : ρ ∈ rows) {z : ℝ} (z0 : 0 ≤ z) {q : ℕ} (hq : q ≤ 2 ^ 180) (a b x : ℝ) :
    (capTerms ρ z 1 q a b x).OnRow ρ := by
  obtain ⟨h1, h2, h3, -⟩ := row_sizes ρ h
  refine ⟨⟨h1, h2, h3, hq, le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_, (bits_pos _).le, le_rfl⟩
  · simp only [capTerms]; linarith [div_nonneg z0 (show (0 : ℝ) ≤ 2 ^ 72 by norm_num)]
  · simp only [capTerms, one_mul]; exact ⟨sBlock_nonneg ρ, le_rfl⟩
  · simp only [capTerms, one_mul]; exact ⟨sPool_nonneg ρ, le_rfl⟩
  · simp only [capTerms]; exact ⟨by linarith [bits_pos 14], add_le_add_right (bits_anti (by norm_num)) 1⟩

/-- The terms of a row at its printed figures. -/
def lineTerms (x : Row × Printed) (q : ℕ) (adv : ℝ) : Terms := capTerms x.1 (x.2.lack3 / 1000) 1 q x.2.order 26900 adv

lemma line_row {x : Row × Printed} (h : x ∈ lines) : x.1 ∈ rows := lines_fst ▸ List.mem_map_of_mem h

lemma line_met {x : Row × Printed} (h : x ∈ lines) {q : ℕ} (hq : q ≤ 2 ^ 180) (adv : ℝ) : (lineTerms x q adv).OnLine x :=
  ⟨cap_onRow (line_row h) (by positivity) hq _ _ _, by rw [lineTerms, cap_lack]; linarith, rfl, rfl⟩

/-- On each row, the terms at the caps meet the premises of the claims on figures and of the chain together. -/
theorem linesMet : ∀ x ∈ lines, (lineTerms x (2 ^ 180) (bits 192)).OnLine x ∧ (lineTerms x (2 ^ 180) (bits 192)).InRange ∧
    bits 192 ≤ (lineTerms x (2 ^ 180) (bits 192)).advK + (lineTerms x (2 ^ 180) (bits 192)).advST := fun x h =>
  ⟨line_met h le_rfl _, (ranges.2.2 x h _ (line_met h le_rfl _)).2, (add_halves _).ge⟩

/-! ## The price of the masks -/

/-- The row 17 of 25. -/
def large : Row := ⟨.ramp, 17, 25, 8, 17, 117500, 21750, 516, 202, 15, 312236, 747, 2963, 5888, 4534937411740177557,
  13229911971821180357, 56⟩
/-- The row 5 of 7 with all five signers active. -/
def small : Row := ⟨.ramp, 5, 7, 2, 5, 115000, 20250, 427, 90, 12, 258382, 333, 2549, 5376, 3105488028661950010,
  12544745358332120153, 50⟩

lemma large_mem : large ∈ rows := by decide
lemma small_mem : small ∈ rows := by decide

lemma large_c₀ (z : ℝ) {w : ℝ} (w0 : 0 ≤ w) (q a b x) : w * (181.2 / 2 ^ 22) ≤ (capTerms large z w q a b x).c₀ := by
  have p := mul_nonneg w0 (sPool_nonneg large)
  have s : 17 * 167.04 / 4 ^ 43 ≤ sBlock large := by
    refine div_le_div_of_nonneg_right (le_max_of_le_right ?_) (by positivity)
    simp only [large]; push_cast; linarith [le_halvedSum]
  have a : w * (2839.68 / 2 ^ 22) ≤ 2 ^ 64 * (w * sBlock large) + 2 ^ 62 * (w * sPool large) := by
    linarith [mul_le_mul_of_nonneg_left s w0]
  have b := mul_le_mul (mul_le_mul_of_nonneg_left Masks.jValue.1.le (show (0 : ℝ) ≤ 0.51 by norm_num)) a (by positivity)
    (mul_nonneg (by norm_num) J_nonneg)
  simp only [Terms.c₀, capTerms]
  push_cast
  linarith

/-- Control: `c₀` passes `2^{-14.5}` at the caps on the row 17 of 25, and it stays under `2^{-16.1}` on the row 5 of 7 with five
active signers. So the range from `2^{-16.2}` to `2^{-14.4}` cannot be narrowed by a tenth at either end. -/
theorem maskRange : (large ∈ rows ∧ (capTerms large 0 1 0 2 2 0).OnRow large ∧ bits 14.5 < (capTerms large 0 1 0 2 2 0).c₀) ∧
    small ∈ rows ∧ ∀ t : Terms, t.OnRow small → t.c₀ < bits 16.1 := by
  refine ⟨⟨large_mem, cap_onRow large_mem le_rfl (by norm_num) _ _ _, lt_of_lt_of_le ?_ (large_c₀ 0 zero_le_one _ _ _ _)⟩,
    small_mem, fun t h => (c₀_le h).trans_lt ?_⟩
  · exact (bits_up (c := 0.7072) 14 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  · refine lt_of_lt_of_le ?_ (bits_low (c := 0.933) 16 10 1 (by norm_num) (by norm_num) (by norm_num))
    norm_num [capOf, sPool, turns, kappaSum, keys_ne, small]

/-! ## The loss from below, at all orders -/

lemma amgm {a c M m : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c) (M0 : 0 ≤ M) (h : m ^ 2 ≤ 4 * c * M) : m ≤ a * c + M * (1 / a) := by
  have e : a * (1 / a) = 1 := mul_one_div_cancel a0.ne'
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have : a * c * (M * (1 / a)) = c * M := by linear_combination c * M * e
  nlinarith [sq_nonneg (a * c - M * (1 / a))]

/-- At the advantage `2⁻¹⁹²`, the lack, the samplers and the best order for the masks bound the loss from below. -/
lemma outer_ge {t : Terms} (c : t.Caps) (hη : 1 ≤ t.ηK) (hx : t.advK + t.advST = bits 192) (a1 : 1 < t.α₁)
    (a2 : 1 < t.α') {z u l m B : ℝ} (hz : exp z ≤ t.Z ^ t.Qa) (z1 : 0 ≤ z ∧ z ≤ 0.5) (hu : 0 ≤ u ∧ u ≤ t.c₀)
    (hl : 0 ≤ l ∧ l ≤ 0.5 ∧ l ≤ t.Λs) (hm : m ^ 2 ≤ 4 * u * 132) (B0 : 0 ≤ B)
    (h : B * 0.6931471808 < m + l + z * (1 - 1 / 2 ^ 14) + 1 / 2 ^ 9 + 133 / 2 ^ 14) :
    (2 : ℝ) ^ B * bits 192 < t.outer t.core := by
  have x0 := bits_pos 192
  have p0 := (post_range c).1
  have y : bits 192 ≤ (t.post + t.ηK * (t.advK + t.advST)) ^ (1 - 1 / t.α') := by
    have a : bits 192 ≤ t.post + t.ηK * (t.advK + t.advST) := by rw [hx]; nlinarith
    refine le_trans ?_ (rpow_le_rpow x0.le a (inv_range a2).1)
    conv_lhs => rw [← rpow_one (bits 192)]
    exact rpow_le_rpow_of_exponent_ge x0 (Proof.bits_lt_one (by norm_num)).le (inv_range a2).2
  have f : exp z ≤ t.factor := by
    have e : 1 ≤ exp (0.51 * t.Qs * t.α' * eps ^ 2) := one_le_exp (by have : 0 ≤ t.α' := by linarith
                                                                      positivity)
    have z0 : 0 ≤ t.Z ^ t.Qa := (exp_pos _).le.trans hz
    have g1 : 1 ≤ cutFactor ^ (t.active * t.Qa) := one_le_pow₀ one_le_cut
    have g2 : 1 ≤ es ^ ((2 * t.active + 2) * t.Qa) := one_le_pow₀ one_le_es
    have s1 := le_mul_of_one_le_right z0 g1
    have s2 := le_mul_of_one_le_right (z0.trans s1) g2
    exact hz.trans (s1.trans (s2.trans (le_mul_of_one_le_right (z0.trans (s1.trans s2)) e)))
  have core : exp (z + -192 * log 2) ≤ t.core := by
    rw [exp_add, ← bits_eq_exp, Terms.core]
    linarith [(mid_range c).1, mul_le_mul f y x0.le ((exp_pos _).le.trans f)]
  refine lt_of_lt_of_le ?_ (outer_mono a1 (exp_pos _).le core)
  rw [outer_exp, bits_eq_exp 192, rpow_def_of_pos two_pos, ← exp_add, exp_lt_exp, bits_lit 9, bits_lit 14]
  obtain ⟨i0, i1⟩ := inv_range a1
  have g := amgm (show 0 < t.α₁ by linarith) hu.1 (by norm_num) hm
  have s := mul_le_mul_of_nonneg_right hl.2.2 i0
  have k := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ t.α₁ by linarith)
  have l1 := log_two_gt_d9
  have l2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le B0
  generalize 1 / t.α₁ = i at *
  have j : 0 ≤ i * (192 * log 2 * (1 - 1 / 2 ^ 14) - l - z * (1 - 1 / 2 ^ 14) - 132) :=
    mul_nonneg (by linarith) (by linarith [hl.2.1, z1.2])
  linarith

lemma exp_le_Z (ρ : Row) {z z' : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (h : z' ≤ z - 1 / 2 ^ 72) (w q a b x) :
    exp z' ≤ (capTerms ρ z w q a b x).Z ^ (capTerms ρ z w q a b x).Qa := by
  have d : 0 ≤ z / 2 ^ 72 := by positivity
  have p : 0 < 1 + z / 2 ^ 72 := by linarith
  have l : z / 2 ^ 72 - (z / 2 ^ 72) ^ 2 ≤ log (1 + z / 2 ^ 72) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos p)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ p]
    nlinarith [pow_nonneg d 3]
  change _ ≤ (1 + z / 2 ^ 72) ^ (2 ^ 72 : ℕ)
  rw [← exp_log p, ← exp_nat_mul, exp_le_exp]
  push_cast
  nlinarith

lemma large_Λs (z w q a b x) : 0.0219 ≤ (capTerms large z w q a b x).Λs := by
  have := low_81_6
  have := bits_pos 66
  have := bits_pos 105.1
  simp only [Terms.Λs, Terms.Λfix, capTerms, large]
  push_cast
  linarith

lemma large_caps (z w a b x) : (capTerms large z w 0 a b x).Caps :=
  ⟨(row_sizes _ large_mem).1, (row_sizes _ large_mem).2.1, (row_sizes _ large_mem).2.2.1, Nat.zero_le _,
    le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Control: on the row 17 of 25, terms that meet `Q_a (Z - 1) + T' Q_a 2⁻⁸⁶ ≤ 0.28` with equality lose more than 0.66 bit at
`2⁻¹⁹²`, at all orders. So the loss of 0.59 bit needs the figure of the row. -/
theorem lackOfRowNeeded (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    let t := capTerms large (0.28 - 17 / 2 ^ 14) 1 0 a b (bits 192)
    t.OnRow large ∧ t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 = 0.28 ∧ t.advK + t.advST = bits 192 ∧
      (2 : ℝ) ^ (0.66 : ℝ) * bits 192 < t.outer t.core := by
  intro t
  have r : t.OnRow large := cap_onRow large_mem (by norm_num) (by norm_num) _ _ _
  refine ⟨r, ?_, add_halves _, outer_ge (z := 0.2789) (u := 1 * (181.2 / 2 ^ 22)) (l := 0.0219) (m := 0.151) r.caps
    (le_add_of_nonneg_right (bits_pos _).le) (add_halves _) ha hb
    (exp_le_Z _ (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _) (by norm_num)
    ⟨by norm_num, large_c₀ _ zero_le_one _ _ _ _⟩ ⟨by norm_num, by norm_num, large_Λs _ _ _ _ _ _⟩ (by norm_num) (by norm_num)
    (by norm_num)⟩
  rw [cap_lack, bits_lit]; simp only [t, capTerms, large]; norm_num

/-- Control: with masks a sixteenth as wide, the squared shifts are 256 times larger, and the row 17 of 25 loses more than
3.5 bits at `2⁻¹⁹²` with no lack at all, at all orders. -/
theorem narrowMasks (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    (2 : ℝ) ^ (3.5 : ℝ) * bits 192 <
      (capTerms large 0 256 0 a b (bits 192)).outer (capTerms large 0 256 0 a b (bits 192)).core :=
  outer_ge (z := 0) (u := 256 * (181.2 / 2 ^ 22)) (l := 0.0219) (m := 2.41) (large_caps _ _ _ _ _)
    (le_add_of_nonneg_right (bits_pos _).le) (add_halves _) ha hb (by simp [capTerms]) (by norm_num)
    ⟨by norm_num, large_c₀ _ (by norm_num) _ _ _ _⟩ ⟨by norm_num, by norm_num, large_Λs _ _ _ _ _ _⟩ (by norm_num)
    (by norm_num) (by norm_num)

/-! ## The statistical terms -/

lemma le_perCall (t : Terms) : 37.5 / 2 ^ 256 ≤ t.perCall := by
  have : 0 ≤ t.Qa * es * bits 6000 := mul_nonneg (mul_nonneg t.Qa.cast_nonneg (by linarith [one_le_es])) (bits_pos _).le
  rw [Terms.perCall, bits_lit 256, bits_lit 252]
  linarith [low_254_9, low_251_8]

/-- Control: with the term `Q_h 2⁻²⁵⁵` that key generation pays once, the terms in `Q_h` pass `2^{-250.7}` for each call. -/
theorem onceTermPasses (t : Terms) : bits 250.7 < t.perCall + bits 255 := by
  rw [bits_lit 255]; linarith [le_perCall t, up_250_7]

/-- With no advantage and `R = 2¹⁰`, each row meets the premises of `NoAdvantage` at `2¹²⁸` calls, and its bound is under `2⁻⁸⁰`.
Control: at the cap of `2¹⁸⁰` calls it still lies on the row, and its bound passes `2⁻⁶¹`. -/
theorem callsMatter : ∀ x ∈ lines, (lineTerms x (2 ^ 128) 0).bound ≤ bits 80 ∧
    (lineTerms x (2 ^ 180) 0).OnLine x ∧ bits 61 < (lineTerms x (2 ^ 180) 0).bound := by
  intro x hx
  have hN := (row_sizes _ (line_row hx)).2.2.2
  have seed (q : ℕ) : 0 ≤ (keysOf x.1).oneSeed q := by unfold Keys.oneSeed; simp only [bits_num]; positivity
  refine ⟨((noAdvantage x hx _ (keysOf x.1) (line_met hx (by norm_num) _) hN (by norm_num [keysOf])
    (le_add_of_nonneg_right (seed _)) rfl rfl rfl (zero_div _) (zero_div _)).1 le_rfl).trans ?_, line_met hx le_rfl _, ?_⟩
  · have a := bits_floor (x := 126.5) 126 (by norm_num)
    have b : bits 90.8 ≤ 0.71 / 2 ^ 90 := (bits_anti (x := 90.5) (by norm_num)).trans
      (bits_up 90 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [bits_lit 80]; simp only [lineTerms, capTerms]; push_cast; linarith
  · set t := lineTerms x (2 ^ 180) 0 with ht
    have h : t.OnLine x := line_met hx le_rfl _
    have adv : t.advK + t.advST = 0 := by simp [ht, lineTerms, capTerms]
    have c0 := (core_le h.row.caps h.row.Z le_rfl h.orders.2 h.row.ηK adv.ge (adv.le.trans (bits_pos 192).le) le_rfl).1
    have o0 : 0 ≤ t.outer t.core := by unfold Terms.outer; positivity
    have Q : (t.Qh : ℝ) = 2 ^ 180 := by simp only [ht, lineTerms, capTerms]; norm_num
    have R : (t.R : ℝ) = 2 ^ 10 := by simp only [ht, lineTerms, capTerms]; norm_num
    have once : 0 ≤ t.once := by
      change 0 ≤ (keysOf x.1).once (2 ^ 180) + t.digests
      simp only [Keys.once, Terms.digests, keysOf, bits_num]; positivity
    have run : t.Qh * (bits 256 + bits 254.9) ≤ t.run := by
      change _ ≤ (keysOf x.1).run t.Qh + _
      have : 0 ≤ ((keysOf x.1).N : ℝ) ^ 2 * bits 512 := mul_nonneg (sq_nonneg _) (bits_pos _).le
      unfold Keys.run; linarith
    have coin : t.Qh * bits 252 ≤ t.coin := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (bits_pos _).le)
    have chk : t.Qh * bits 251.8 ≤ t.chk := by
      have := bits_pos 169.9
      have : 0 ≤ bits 219 + t.Qs * t.active * bits 159 + t.Qs * bits 240 + t.Qa * t.f * bits 169.9 := by
        simp only [bits_num]; positivity
      unfold Terms.chk; linarith
    rw [Q, bits_lit] at run coin
    rw [Q] at chk
    rw [Terms.bound, Terms.perKey, R, bits_lit 61]
    linarith [low_254_9, low_251_8]

/-- The additive terms lead the bound: on each row, with no call and the other counts at their caps, the bound for one key
passes `2^{-93.5}`, where the term of the core at advantages that sum to `2⁻¹⁹²` stays under `2⁻¹⁹¹`. -/
theorem additiveLeads : ∀ x ∈ lines, let t := lineTerms x 0 (bits 192)
    t.OnLine x ∧ t.outer t.core ≤ bits 191 ∧ bits 93.5 < t.perKey := by
  intro x hx t
  have h : t.OnLine x := line_met hx (Nat.zero_le _) _
  have adv : t.advK + t.advST = bits 192 := add_halves _
  have l := (loss x hx t h adv.ge).2
  have two : (2 : ℝ) ^ (0.59 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
  have c0 := (core_le h.row.caps h.row.Z le_rfl h.orders.2 h.row.ηK (adv ▸ (bits_pos _).le) adv.le le_rfl).1
  have o0 : 0 ≤ t.outer t.core := by unfold Terms.outer; positivity
  refine ⟨h, l.trans ?_, ?_⟩
  · rw [adv, bits_lit 192, bits_lit 191]; linarith
  · have a : (3 : ℝ) ≤ t.active := by exact_mod_cast (three_le _ (line_row hx)).trans (min_le_left _ _)
    have s : (t.Qs : ℝ) = 2 ^ 64 := by simp only [t, lineTerms, capTerms]; norm_num
    have b : bits 93.5 ≤ 0.7072 / 2 ^ 93 := bits_up 93 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have run : 0 ≤ t.run := by
      have := bits_pos 254.9
      change 0 ≤ (keysOf x.1).run t.Qh + _
      simp only [Keys.run, bits_num]; positivity
    have coin : 0 ≤ t.coin := by unfold Terms.coin; simp only [bits_num]; positivity
    have chk : t.Qs * t.active * bits 159 ≤ t.chk := by
      have := bits_pos 169.9
      have := bits_pos 251.8
      have : 0 ≤ bits 219 + t.Qh * bits 251.8 + t.Qs * bits 240 + t.Qa * t.f * bits 169.9 := by
        simp only [bits_num]; positivity
      unfold Terms.chk; linarith
    rw [s, bits_lit] at chk
    unfold Terms.perKey
    linarith

lemma half_pow {u : ℝ} {n m k : ℕ} (h : 1 / 2 ≤ u ^ m) (e : n = m * k) : (1 / 2) ^ k ≤ u ^ n := by
  rw [e, pow_mul]; gcongr

/-- Controls: with an abort at the 64th heavy draw the figure passes `2⁻⁴¹⁷`, and the bound on a loop of half as many
rounds passes `2⁻³⁶⁹`. -/
theorem capsNeeded : bits 417 < (0.28 * exp 1 / 64) ^ 64 ∧ bits 369 < (1 - stops) ^ 2 ^ 17 := by
  constructor
  · rw [bits_lit]
    calc _ < (0.28 * 2.7182818283 / 64 : ℝ) ^ 64 := by norm_num
      _ ≤ _ := by gcongr; exact exp_one_gt_d9.le
  · have a : (1 / 2 : ℝ) ≤ (1 - stops) ^ 2 ^ 9 := by
      have := one_add_mul_le_pow (a := -stops) (by linarith [stops_range.2]) (2 ^ 9)
      refine le_trans ?_ (this.trans_eq (by rw [← sub_eq_add_neg]))
      push_cast
      linarith [stops_range.2]
    have c : bits 369 < (1 / 2) ^ 256 := by rw [bits_lit]; norm_num
    have d : (2 : ℕ) ^ 17 = 2 ^ 9 * 256 := by norm_num
    exact c.trans_le (half_pow a d)

/-! ## Table 2 -/

/-- Shared values at the distance 511 at each place of the direction, `2³¹` at `u`, one at each half and zero elsewhere. -/
def spread : Relation.Shared ℤ where
  kappa := 0
  leaf := fun | .dir _ => 511 | .u => 2 ^ 32
  later := fun | .half _ => 1 | e => e.centre
  sums := fun _ => 1

lemma spread_distance (e : Relation.Entry) : Squares.distance 0 spread e =
    match e with | .inl (.dir _) => 511 | .inl .u => 2 ^ 31 | .inr (.half _) => 1 | _ => 0 := by
  rcases e with e | e <;> cases e <;>
    simp [Squares.distance, spread, Relation.Shared.entry, Relation.Entry.centre, Relation.Leaf.centre]

lemma spread_total : ∑ e, Squares.share 0 spread e = 257 * (511 ^ 2 / 4 ^ 9) + 14 := by
  rw [Fintype.sum_sum_type, sum_leaf, sum_later]
  simp [Squares.share, spread_distance, Relation.Entry.size, Relation.Leaf.size, Relation.Later.size]
  norm_num

/-- These values meet the table. Control: on one piece each, the squared shifts of seventeen such proofs pass `s_block` on the
row 17 of 25, so the bound needs the split over two pieces, or the smaller count of honest provers. -/
theorem splitNeeded : Squares.Table 0 spread ∧ sBlock large < ∑ _i : Fin 17, ∑ e, (proofEntry 0 spread false e).square := by
  constructor
  · refine ⟨fun e => ?_, fun e h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
      by rw [spread_total]; norm_num⟩
    · rcases e with e | e <;> cases e <;>
        simp [spread_distance, Relation.Entry.size, Relation.Leaf.size, Relation.Later.size]
    · rcases e with e | e <;> cases e <;>
        first | exact absurd rfl (h _) | simp [spread_distance, Relation.Entry.size, Relation.Leaf.size, Relation.Later.size]
    all_goals simp [Squares.share, spread_distance, Relation.Entry.size, Relation.Leaf.size, Relation.Later.size]
    all_goals norm_num
  · have : sBlock large ≤ 2840 / 4 ^ 43 := by
      refine div_le_div_of_nonneg_right (max_le ?_ ?_) (by positivity)
      · rw [proofSum_eq]; norm_num [large]
      · simp only [large]; push_cast; linarith [halvedSum_le]
    refine this.trans_lt ?_
    have e : ∑ e, (proofEntry 0 spread false e).square = (∑ e, Squares.share 0 spread e) / 4 ^ 43 := by
      simp only [Masks.Entry.square, proofEntry, pow_add, ← div_div, ← sum_div, Bool.false_eq_true, if_false, Squares.share]
    rw [e, spread_total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end Pingo.Bound.Witness
