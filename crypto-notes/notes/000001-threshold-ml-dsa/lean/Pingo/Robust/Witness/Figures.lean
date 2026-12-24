import Pingo.Robust.Proof.Figures.Loss
import Pingo.Robust.Proof.Figures.Small
import Pingo.Robust.Proof.Figures.Strikes
import Pingo.Robust.Proof.Figures.Blocks
import Pingo.Robust.Proof.Figures.Whole
import Pingo.Robust.Proof.Responses.Norms
import Pingo.Bound.Witness.Figures

/-! # Robust Pingo: the figures at the rows, and controls

Terms at the caps, entries near their bounds and audits at powers of two meet the premises of the claims on figures. Controls show
that the figures cannot be narrowed much, and that each claim fails where one of its conditions is dropped. -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Pingo.Robust.Witness.Figures
open Real Finset Common
open Glaze.Proof (bits_pos bits_lit bits_anti bits_169_9 one_le_es)
open Pingo.Bound (Printed Keys proofSum halvedSum proofEntry)
open Pingo.Bound.Proof
open Pingo.Bound.Witness (keysOf large large_mem spread)
open Pingo.Robust.Proof.Figures
open Coin (Row)
open scoped ENNReal

/-! ## Terms at the caps -/

/-- The terms of a row at the caps, with `Q_a (Z - 1) = z`, the sum `s` over a block, `q` calls, `n` tests, the orders `a` and `b`, two
advantages of `2⁻¹⁹³` each, and none against the keys for claims. -/
def capTerms (ρ : Row) (z s : ℝ) (q n : ℕ) (a b : ℝ) : Terms :=
  { toTerms := { Bound.Witness.capTerms ρ z 1 q a b (bits 192) with sBlock := s }, N := ρ.N, Qt := n, euf := 0 }
/-- The terms of a row at its printed figures. -/
def lineTerms (x : (Row × Limits) × Printed × ℕ) : Terms :=
  capTerms x.1.1 (x.2.1.lack3 / 1000) (sBlock x.1.1 x.1.2) (2 ^ 180) (2 ^ 76) x.2.2 26900

lemma sBlock_nonneg (ρ : Row) (L : Limits) : 0 ≤ sBlock ρ L := by
  have : 0 ≤ proofSum := by rw [proofSum_eq]; norm_num
  exact div_nonneg (le_max_of_le_left (by positivity)) (by positivity)

lemma cap_met {x} (hx : x ∈ lines) {q : ℕ} (hq : q ≤ 2 ^ 180) (n : ℕ) :
    (capTerms x.1.1 (x.2.1.lack3 / 1000) (sBlock x.1.1 x.1.2) q n x.2.2 26900).OnLine x := by
  obtain ⟨⟨c, sizes, Z, J, -, pool, η, Λ⟩, lack, -⟩ := Bound.Witness.line_met (lines_base x hx) hq (bits 192)
  exact ⟨⟨⟨⟨c.T, c.active, c.f, c.Qh, c.Qn, c.Qp, c.Qa, c.Qs⟩, sizes, Z, J, ⟨le_rfl, Bound.Witness.sBlock_nonneg _⟩, pool, η, Λ⟩,
    lack, rfl, rfl⟩, ⟨sBlock_nonneg .., le_rfl⟩, rfl⟩

/-- On each of the three rows, the terms at all caps and at the whole of `s_block` meet the premises of the claims on the loss and on the free
terms together. -/
theorem linesMet : lines.length = 3 ∧ ∀ x ∈ lines, let t := lineTerms x
    (t.OnLine x ∧ t.sBlock = sBlock x.1.1 x.1.2 ∧ t.advK + t.advST = bits 192) ∧
    t.Caps ∧ t.Qt = 2 ^ 76 ∧ t.N ≤ 25 ∧ (keysOf x.1.1).N = t.N ∧ t.runK = (keysOf x.1.1).run t.Qh := by
  refine ⟨rfl, fun x hx => ?_⟩
  have h := cap_met hx le_rfl (2 ^ 76)
  have c := h.base.row.caps
  exact ⟨⟨h, rfl, add_halves _⟩, ⟨c.T, c.active, c.f, c.Qh, c.Qn, c.Qp, c.Qa, c.Qs⟩, rfl,
    (Bound.Witness.row_sizes _ (Bound.Witness.line_row (lines_base x hx))).2.2.2, rfl, rfl⟩

/-! ## The loss from below, at all orders -/

/-- The bounds of R1 on the row 17 of 25. -/
def bounds : Limits := ⟨669000, 399000, 15, 103⟩
lemma large_limits : (large, bounds) ∈ limits := List.getElem_mem (l := limits) (n := 2) (by decide)

lemma outer_gt {s s' m B : ℝ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (s0 : 0 ≤ s') (hs : s' / 4 ^ 43 ≤ s)
    (hm : m ^ 2 ≤ 4 * (0.51 * (1 / 7.9885) * (s' / 2 ^ 22)) * 132) (B0 : 0 ≤ B)
    (h : B * 0.6931471808 < m + 0.0219 + 0.1959 * (1 - 1 / 2 ^ 14) + 1 / 2 ^ 9 + 133 / 2 ^ 14) :
    (2 : ℝ) ^ (0.02 + B) * bits 192 < (capTerms large 0.196 s 0 0 a b).outer (capTerms large 0.196 s 0 0 a b).core := by
  set t := capTerms large 0.196 s 0 0 a b
  have c := Bound.Witness.large_caps 0.196 1 a b (bits 192)
  have Z : exp 0.1959 ≤ (lifted t s).Z ^ (lifted t s).Qa := by
    have Z0 : 0 ≤ t.Z := by simp only [t, capTerms, Bound.Witness.capTerms]; positivity
    exact (Bound.Witness.exp_le_Z large (by norm_num) (by norm_num) (by norm_num) 1 0 a b (bits 192)).trans
      (pow_le_pow_left₀ Z0 (le_mul_of_one_le_right Z0 (one_le_widening _)) _)
  have c₀ : 0.51 * (1 / 7.9885) * (s' / 2 ^ 22) ≤ (lifted t s).c₀ := by
    have p := Bound.Witness.sPool_nonneg large
    simp only [Bound.Terms.c₀, lifted, t, capTerms, Bound.Witness.capTerms]
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left Masks.jValue.1.le (by norm_num)) (by linarith) (by positivity)
      (mul_nonneg (by norm_num) J_nonneg)
  have base := Bound.Witness.outer_ge (t := lifted t s) ⟨c.T, c.active, c.f, c.Qh, c.Qn, c.Qp, c.Qa, c.Qs⟩
    (le_add_of_nonneg_right (bits_pos _).le) (add_halves _) ha hb Z (by norm_num) ⟨by positivity, c₀⟩
    ⟨by norm_num, by norm_num, Bound.Witness.large_Λs 0.196 1 0 a b (bits 192)⟩ hm B0 h
  have e : (2 : ℝ) ^ (0.02 : ℝ) ≤ exp (t.α₁ * (0.51 * t.J * (t.Qs * (t.sBlock - s))) + (bits 5.9 - bits 9)) := by
    rw [show t.sBlock - s = 0 from sub_self s, rpow_def_of_pos two_pos, exp_le_exp, bits, bits, bits_lit 9]
    linarith [low_5_9, log_two_lt_d9]
  rw [outer_eq s, core_eq s, rpow_add two_pos, mul_assoc]
  exact mul_lt_mul' e base (mul_nonneg (by positivity) (bits_pos _).le) (exp_pos _)

/-- Control: take the row 17 of 25, with the lack of the row, the caps on attempts, blocks and pools and the whole of `s_block`. At the listed orders
these terms meet the premises of the claim on the loss. At all orders the last term loses more than 0.59 bit at `2⁻¹⁹²`. So the 0.56 bit of
code/calc/variants/pingo_terms.out for this row does
not carry over, and 0.62 bit cannot be narrowed by more than 0.03. -/
theorem baseLossPassed : let t := capTerms large 0.196 (sBlock large bounds) 0 0
    (t 1530 26900).OnLine lines[2] ∧ ∀ a b : ℝ, 1 < a → 1 < b → (2 : ℝ) ^ (0.59 : ℝ) * bits 192 < (t a b).outer (t a b).core := by
  refine ⟨?_, fun a b ha hb => ?_⟩
  · rw [show (0.196 : ℝ) = (196 : ℕ) / 1000 by norm_num, show (1530 : ℝ) = (1530 : ℕ) by norm_num]
    exact cap_met (List.getElem_mem (l := lines) (n := 2) (by decide)) (Nat.zero_le _) 0
  refine lt_of_eq_of_lt (by norm_num) (outer_gt (s' := 3715.18) (m := 0.1727) (B := 0.57) ha hb (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num))
  refine div_le_div_of_nonneg_right (le_max_of_le_right ?_) (by positivity)
  simp only [large, bounds]; push_cast; linarith [le_halvedSum]

/-- A nonce and an error with equal coefficients, just within the bounds of the row 17 of 25. -/
def flatY : Vec 5 ℤ := fun _ => 59131
def flatE : Vec 6 ℤ := fun _ => 10180

lemma flat_within (h : Fin 11) : squares flatY flatE h ≤ (bounds.at h : ℤ) ^ 2 := by
  unfold squares Limits.at
  split_ifs
  · have : (#{t : Fin (5 * 256) | t.val / 128 = h.val} : ℤ) ≤ 128 := by exact_mod_cast Proof.Responses.card_half h
    simp only [flatY, bounds, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  · simp only [flatE, bounds, sum_const, card_univ, Fintype.card_fin]; norm_num

/-- The squared shifts of these entries on one kept piece, at the sizes `m` for the nonce and `m'` for the error. -/
def flatSum (m m' : ℕ) : ℝ := ∑ t, (⟨m, flatY t, false⟩ : Masks.Entry).square + ∑ t, (⟨m', flatE t, false⟩ : Masks.Entry).square

/-- Control: these entries lie within the bounds, and in the range of Lemma 3 of proofs/pingo.md at the step of that file too. If they are masked at that step, the nine
honest signers of a block on the row 17 of 25 make the last term lose more than 1.3 bits at `2⁻¹⁹²`, at all orders. -/
theorem baseStep (a b : ℝ) (ha : 1 < a) (hb : 1 < b) : (∀ h, squares flatY flatE h ≤ (bounds.at h : ℤ) ^ 2) ∧
    ((∀ u, |flatY u| ≤ 2 ^ (15 + 4)) ∧ ∀ u, |flatE u| ≤ 2 ^ (13 + 4)) ∧
    let t := capTerms large 0.196 (9 * flatSum 15 13) 0 0 a b; (2 : ℝ) ^ (1.3 : ℝ) * bits 192 < t.outer t.core := by
  refine ⟨flat_within, ⟨fun _ => by norm_num [flatY], fun _ => by norm_num [flatE]⟩, lt_of_eq_of_lt (by norm_num)
    (outer_gt (s' := 58859) (m := 0.687) (B := 1.28) ha hb (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num))⟩
  norm_num [flatSum, Masks.Entry.square, flatY, flatE]

/-! ## Blocks -/

/-- The proofs of the witness `spread` of lean/Pingo/Bound/Witness/Figures.lean with the entries above meet the premises on blocks, for nine signers on one kept piece and for seventeen on
two. Controls: the squared shifts of ten such signers on one piece pass `s_block`, and the count of kept pieces passes `2⁸⁰` at the caps. -/
theorem blocksMet : ((large, bounds) ∈ limits ∧ Squares.Table 0 spread ∧ (∀ h, squares flatY flatE h ≤ (bounds.at h : ℤ) ^ 2) ∧
      large.T - large.f = 9 ∧ large.T = 17) ∧
    sBlock large bounds < ∑ _i : Fin 10, (∑ u, (proofEntry 0 spread false u).square + ∑ u, (bounds.entry flatY flatE false u).square) ∧
    2 ^ 80 < Bound.pieces large (2 ^ 64) (2 ^ 62) + 2 * (2 ^ 64 * large.T * 2860) := by
  refine ⟨⟨large_limits, Bound.Witness.splitNeeded.1, flat_within, rfl, rfl⟩, ?_, by
    norm_num [Bound.pieces, Bound.turns, entries_eq, keys_ne, large]⟩
  have a : ∑ e, (proofEntry 0 spread false e).square = (∑ e, Squares.share 0 spread e) / 4 ^ 43 := by
    simp only [Masks.Entry.square, proofEntry, pow_add, ← div_div, ← sum_div, Bool.false_eq_true, if_false, Squares.share]
  have b : flatSum 18 16 ≤ ∑ u, (bounds.entry flatY flatE false u).square := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    refine le_add_of_nonneg_right (sum_nonneg fun u _ => ?_)
    simp only [Masks.Entry.square, Limits.entry]; positivity
  refine ((sBlock_le ..).trans_lt ?_).trans_le (sum_le_sum fun _ _ => add_le_add_right b _)
  rw [a, Bound.Witness.spread_total]
  simp only [flatSum, Masks.Entry.square, flatY, flatE, sum_const, card_univ, Fintype.card_fin, large, bounds]
  norm_num

/-! ## The additive terms -/

lemma free_ge (n : ℕ) : let t := capTerms large 0 0 0 n 2 2
    1.2825 / 2 ^ 90 + n / 2 ^ 181 ≤ t.run + t.coin + t.chk + t.mid + t.post := by
  intro t
  have c := Bound.Witness.large_caps 0 1 2 2 (bits 192)
  have c' : t.Caps := ⟨c.T, c.active, c.f, c.Qh, c.Qn, c.Qp, c.Qa, c.Qs⟩
  have m := (mid_range c').1
  have p := (post_range c').1
  have := bits_pos 169.9
  have := low_166_5
  have e : t.run + t.coin + t.chk = 25 ^ 2 * bits 512 + 25 * bits 130 + (bits 219 + 2 ^ 64 * 17 * bits 159 + 2 ^ 64 * bits 240 +
      2 ^ 72 * 8 * bits 169.9) + n * bits 181 + 2 ^ 72 * 17 * bits 166.5 := by
    simp only [t, capTerms, Bound.Witness.capTerms, Terms.run, Terms.chk, Bound.Terms.run, Bound.Terms.coin, Bound.Terms.chk, keysOf,
      Keys.run, large, bits]
    push_cast; ring
  rw [e]
  simp only [bits, bits_num] at *
  linarith

/-- Controls on the row 17 of 25, at the caps on attempts and blocks, with no call. The terms that read no call pass `2^(-89.7)`, so the `2^(-90.8)` of
`SmallTerms` in lean/Pingo/Bound/Statement/Figures.lean does not carry over. With `2⁸⁷` tests in place of `2⁷⁶` they pass `2^(-89.6)`. -/
theorem freeReached : (let t := capTerms large 0 0 0 0 2 2; bits 89.7 < t.run + t.coin + t.chk + t.mid + t.post) ∧
    let t := capTerms large 0 0 0 (2 ^ 87) 2 2
    (t.Caps ∧ t.N = 25 ∧ (keysOf large).N = t.N ∧ t.runK = (keysOf large).run t.Qh) ∧ bits 89.6 + t.N * t.euf + t.Qh * bits 250.3 + (t.Qh : ℝ) ^ 2 * bits 512 < t.run + t.coin + t.chk + t.mid + t.post := by
  have c := Bound.Witness.large_caps 0 1 2 2 (bits 192)
  refine ⟨lt_of_lt_of_le ?_ (free_ge _), ⟨⟨c.T, c.active, c.f, c.Qh, c.Qn, c.Qp, c.Qa, c.Qs⟩, rfl, rfl, rfl⟩,
    lt_of_lt_of_le ?_ (free_ge _)⟩
  · exact (bits_up (c := 0.6156) 89 10 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  · have : bits 89.6 ≤ 0.6598 / 2 ^ 89 := bits_up 89 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [capTerms, Bound.Witness.capTerms]
    push_cast
    linarith

/-- On each row the terms of `linesMet`, at `R = 2¹⁰`, meet the whole bound at `y = 2⁻¹⁹²`, and `R 2^(-89.6)` is `2^(-57.6)` at `R = 2³²`. Control: on the row 17 of 25, with `2⁸⁷` tests
in place of `2⁷⁶` and all other premises in force, the bound passes the printed sum. -/
theorem wholeMet : (∀ x ∈ lines, let t := lineTerms x
      t.bound ≤ t.once + t.R * (bits 89.6 + t.N * t.euf + t.Qh * bits 250.3 + (t.Qh : ℝ) ^ 2 * bits 512 + (2 : ℝ) ^ (0.62 : ℝ) * bits 192)) ∧
    2 ^ 32 * bits 89.6 = bits 57.6 ∧
    let t := capTerms large ((196 : ℕ) / 1000) (sBlock large bounds) 0 (2 ^ 87) (1530 : ℕ) 26900
    (t.OnLine lines[2] ∧ t.N = 25 ∧ (keysOf large).N = t.N ∧ t.runK = (keysOf large).run t.Qh ∧ t.advK + t.advST = bits 192) ∧
      t.once + t.R * (bits 89.6 + t.N * t.euf + t.Qh * bits 250.3 + (t.Qh : ℝ) ^ 2 * bits 512 + (2 : ℝ) ^ (0.62 : ℝ) * bits 192) < t.bound := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨⟨on, -, adv⟩, -, Qt, N, k, run⟩ := linesMet.2 x hx
    exact Proof.whole x hx _ _ _ on Qt.le N k run (adv ▸ (bits_pos _).le) adv.le le_rfl
  · simp only [bits, Glaze.Terms.bits]
    rw [← rpow_natCast, ← rpow_add two_pos]; norm_num
  intro t
  have on : t.OnLine lines[2] := cap_met (List.getElem_mem (l := lines) (n := 2) (by decide)) (Nat.zero_le _) _
  have r := on.base.row.caps
  have c : t.Caps := ⟨r.T, r.active, r.f, r.Qh, r.Qn, r.Qp, r.Qa, r.Qs⟩
  refine ⟨⟨on, rfl, rfl, rfl, add_halves _⟩, add_lt_add_right (mul_lt_mul_of_pos_left ?_ (show (0 : ℝ) < (2 ^ 10 : ℕ) by positivity)) _⟩
  have low : 1.2825 / 2 ^ 90 + ((2 ^ 87 : ℕ) : ℝ) / 2 ^ 181 ≤ t.run + t.coin + t.chk + t.mid + t.post := free_ge _
  have last : 0 ≤ t.outer t.core := by
    have : 0 ≤ t.core := by
      have := factor_nonneg (t := lifted t 0) (one_le_mul_of_one_le_of_one_le on.base.row.Z (one_le_widening _))
      rw [core_eq 0]
      exact add_nonneg (mid_range c).1 (mul_nonneg this (rpow_nonneg (add_nonneg (post_range c).1
        (mul_nonneg on.base.row.ηK.1 ((bits_pos 192).le.trans_eq (add_halves _).symm))) _))
    unfold Terms.outer; positivity
  have two : (2 : ℝ) ^ (0.62 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
  have up : bits 89.6 ≤ 0.6598 / 2 ^ 89 := bits_up 89 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have small := mul_le_mul_of_nonneg_right two (bits_pos 192).le
  have e : t.euf = 0 ∧ t.Qh = 0 := ⟨rfl, rfl⟩
  rw [e.1, e.2]
  simp only [bits, bits_lit 192] at *
  push_cast at *
  linarith [(mid_range c).2, (post_range c).2]

/-- Controls: a test in the extension field alone passes `2⁻¹⁸²`, and twelve bounds in place of eleven pass `2^(-166.5)`. -/
theorem addedReached : bits 182 < 4 / (q : ℝ) ^ 8 ∧ bits 166.5 < 12 * bits 170 := by
  refine ⟨?_, up_166_5.trans_lt ?_⟩ <;> simp only [bits, bits_num, q_cast] <;> norm_num

/-! ## Strikes -/

/-- The chances of a strike, of a failure at level 40 and of neither. -/
def weight : Bool × Bool → ℝ
  | (true, false) => 1 / 2 ^ 12 | (false, true) => 1 / 2 ^ 40 | (false, false) => 1 - 1 / 2 ^ 12 - 1 / 2 ^ 40 | (true, true) => 0
lemma weight_nonneg (x) : 0 ≤ weight x := by rcases x with ⟨_ | _, _ | _⟩ <;> norm_num [weight]
/-- An audit with these chances. -/
def audit : PMF (Bool × Bool) := .ofFintype (fun x => .ofReal (weight x)) <| by
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => weight_nonneg x]; norm_num [Fintype.sum_prod_type, weight]
/-- A failure, or `k` strikes among the last 1,024 audits. -/
def Late (k : ℕ) {n : ℕ} (x : Fin n → Bool × Bool) : Prop := ∃ t, (x t).2 ∨ k ≤ #{s | s ≤ t ∧ t.val < s.val + 1024 ∧ (x s).1}

lemma mass_ne_top {α : Type} (p : PMF α) (E : α → Prop) : p.toOuterMeasure {a | E a} ≠ ⊤ := mean_ind p E ▸ mean_ind_ne_top p E
lemma audit_mass (P : Bool × Bool → Prop) [DecidablePred P] : audit.toOuterMeasure {x | P x} = .ofReal (∑ x with P x, weight x) := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg fun x _ => weight_nonneg x, sum_filter]
  exact sum_congr rfl fun x _ => by simp [Set.indicator_apply, audit]
lemma audit_strike : (audit.toOuterMeasure {x | x.1}).toReal = bits 12 := by
  rw [audit_mass, ENNReal.toReal_ofReal (sum_nonneg fun x _ => weight_nonneg x), bits, bits_lit]
  norm_num [sum_filter, Fintype.sum_prod_type, weight]
lemma audit_failure : (audit.toOuterMeasure {x | x.2}).toReal = bits 40 := by
  rw [audit_mass, ENNReal.toReal_ofReal (sum_nonneg fun x _ => weight_nonneg x), bits, bits_lit]
  norm_num [sum_filter, Fintype.sum_prod_type, weight]

/-- A failure anywhere, or strikes at exactly `k` of the audits, bound the chance from below. -/
lemma late_ge (k n : ℕ) (n0 : 0 < n) (hn : n ≤ 1024) :
    1 + n.choose k * ((1 / 2 ^ 12) ^ k * (1 - 1 / 2 ^ 12 - 1 / 2 ^ 40) ^ (n - k)) - (1 - 1 / 2 ^ 40) ^ n ≤
      ((indep fun _ : Fin n => audit).toOuterMeasure {x | Late k x}).toReal := by
  let only (S : Finset (Fin n)) (s : Fin n) : Bool × Bool := (s ∈ S, false)
  have inj : Function.Injective only := fun S S' e => Finset.ext fun s => by simpa [only] using congrFun e s
  have point (x : Fin n → Bool × Bool) : ∑ S ∈ powersetCard k univ, ind (x = only S) + 1 ≤
      ind (Late k x) + ind (∀ s ∈ (univ : Finset (Fin n)), ¬ (x s).2) := by
    by_cases h : ∃ S ∈ powersetCard k univ, x = only S
    · obtain ⟨S, hS, rfl⟩ := h
      rw [sum_eq_single_of_mem S hS fun S' _ ne => ind_neg fun e => ne (inj e).symm, ind_pos rfl, ind_pos, ind_pos (by simp [only])]
      refine ⟨⟨n - 1, by omega⟩, .inr ((mem_powersetCard.1 hS).2.ge.trans (card_le_card fun s hs => ?_))⟩
      simp only [mem_filter, mem_univ, Fin.le_def, only, hs, decide_true, true_and, and_true]
      omega
    · rw [sum_eq_zero fun S hS => ind_neg fun e => h ⟨S, hS, e⟩, zero_add]
      by_cases k' : ∀ s ∈ (univ : Finset (Fin n)), ¬ (x s).2
      · rw [ind_pos k']; exact le_add_self
      · obtain ⟨s, hs⟩ := not_forall.1 k'
        rw [ind_pos (p := Late k x) ⟨s, .inl (by simpa using hs)⟩]; exact le_self_add
  have m := mean_mono (indep fun _ : Fin n => audit) fun x _ => point x
  have one (S) (hS : S ∈ powersetCard k (univ : Finset (Fin n))) : mean (indep fun _ => audit) (fun x => ind (x = only S)) =
      .ofReal ((1 / 2 ^ 12) ^ k * (1 - 1 / 2 ^ 12 - 1 / 2 ^ 40) ^ (n - k)) := by
    rw [mean_ind_eq, indep_apply, ← prod_mul_prod_compl S, prod_congr rfl (g := fun _ => audit (true, false)) fun s hs => by simp [only, hs],
      prod_congr (s₁ := Sᶜ) rfl (g := fun _ => audit (false, false)) fun s hs => by simp [only, mem_compl.1 hs], prod_const, prod_const, card_compl,
      Fintype.card_fin, (mem_powersetCard.1 hS).2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by norm_num)]
    rfl
  have none : audit.toOuterMeasure {x | ¬ x.2} = .ofReal (1 - 1 / 2 ^ 40) := by
    rw [audit_mass]; norm_num [sum_filter, Fintype.sum_prod_type, weight]
  rw [mean_add_const, mean_sum, sum_congr rfl one, sum_const, card_powersetCard, card_univ, Fintype.card_fin, mean_add, mean_all _ _ fun b : Bool × Bool => ¬ b.2,
    prod_const, card_univ, Fintype.card_fin, mean_ind, mean_ind, none, ← ENNReal.ofReal_pow (by norm_num)] at m
  have r := toReal_le_add (mass_ne_top _ _) ENNReal.ofReal_ne_top m
  rw [ENNReal.toReal_add (by rw [nsmul_eq_mul]; finiteness) ENNReal.one_ne_top, ENNReal.toReal_nsmul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one, nsmul_eq_mul] at r
  linarith

lemma up_39_8 : bits 39.8 ≤ 0.5744 / 2 ^ 39 := bits_up 39 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Audits that strike with chance `2⁻¹²` and fail with chance `2⁻⁴⁰` meet the premises of the claim on strikes. So `n` of them make a party late with
chance at most `n 2^(-39.8)`, and one of them does so with chance `2⁻⁴⁰` or more. Control: with eight strikes in place of nine, 1,024 such audits make it late with a chance above `1024 · 2^(-39.8)`. -/
theorem eightStrikes : ((audit.toOuterMeasure {x | x.1}).toReal ≤ 1.01 * bits 12 ∧ (audit.toOuterMeasure {x | x.2}).toReal ≤ 1.01 * bits 40) ∧
    (∀ n : ℕ, ((indep fun _ : Fin n => audit).toOuterMeasure {x | Late 9 x}).toReal ≤ n * bits 39.8) ∧ bits 40 ≤ ((indep fun _ : Fin 1 => audit).toOuterMeasure {x | Late 9 x}).toReal ∧
    1024 * bits 39.8 < ((indep fun _ : Fin 1024 => audit).toOuterMeasure {x | Late 8 x}).toReal := by
  have s : (audit.toOuterMeasure {x | x.1}).toReal ≤ 1.01 * bits 12 := by rw [audit_strike]; linarith [bits_pos 12]
  have f : (audit.toOuterMeasure {x | x.2}).toReal ≤ 1.01 * bits 40 := by rw [audit_failure]; linarith [bits_pos 40]
  refine ⟨⟨s, f⟩, fun n => Proof.strikes n _ (fun _ => s) fun _ => f, le_trans ?_ (late_ge 9 1 one_pos (by norm_num)), ?_⟩
  · rw [bits, bits_lit]; norm_num [Nat.choose]
  · have l := late_ge 8 1024 (by norm_num) le_rfl
    have c : ((1024 + 1 - 8 : ℕ) : ℝ) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ ((1024 : ℕ).choose 8 : ℝ) := Nat.pow_le_choose 8 1024
    have a : (0.75 : ℝ) ≤ (1 - 1 / 2 ^ 12 - 1 / 2 ^ 40) ^ (1024 - 8) := by norm_num
    have b : (1 - 1 / 2 ^ 40 : ℝ) ^ 1024 ≤ 1 - 1023 / 2 ^ 40 := by norm_num
    have d := mul_le_mul c (mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ (1 / 2 ^ 12) ^ 8 by norm_num)) (by norm_num) (Nat.cast_nonneg _)
    have e : (2.6 / 10 ^ 10 : ℝ) ≤ ((1024 + 1 - 8 : ℕ) : ℝ) ^ 8 / ((8 : ℕ).factorial : ℝ) * ((1 / 2 ^ 12) ^ 8 * 0.75) := by
      norm_num [Nat.factorial]
    refine lt_of_lt_of_le ?_ (((sub_le_sub (add_le_add_right (e.trans d) 1) b)).trans l)
    linarith [up_39_8]

/-- Control: nine audits that repeat one outcome each have the distribution above, and they make a party late with a chance above `9 · 2^(-39.8)`. So the claim on
strikes needs independent audits. -/
theorem independenceNeeded : let μ := audit.map fun y (_ : Fin 9) => y
    (∀ t, μ.map (· t) = audit) ∧ 9 * bits 39.8 < (μ.toOuterMeasure {x | Late 9 x}).toReal := by
  refine ⟨fun t => (PMF.map_comp ..).trans (PMF.map_id _), ?_⟩
  have : audit.toOuterMeasure {x | x.1} ≤ (audit.map fun y (_ : Fin 9) => y).toOuterMeasure {x | Late 9 x} := by
    rw [PMF.toOuterMeasure_map_apply]
    refine audit.toOuterMeasure.mono fun y (hy : y.1 = true) => ⟨8, .inr ?_⟩
    simp only [hy]; decide
  refine lt_of_lt_of_le ?_ (ENNReal.toReal_mono (mass_ne_top _ _) this)
  rw [audit_strike, bits, bits, bits_lit 12]
  linarith [up_39_8]

end Pingo.Robust.Witness.Figures
