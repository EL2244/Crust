import Pingo.Robust.Statement.Figures
import Pingo.Bound.Proof.Loss
/-! # Robust Pingo: the loss of the reduction

The wider cut moves into `Z`, and the price of the blocks is split off as a factor. What remains is a term of the bound of proofs/pingo.md (`Bound.Terms`). -/
set_option exponentiation.threshold 700
noncomputable section
namespace Pingo.Robust.Proof
open Real
open Glaze.Proof (bits_pos bits_lit)
open Pingo.Bound.Proof
open Pingo.Bound (Printed proofSum halvedSum sPool turns kappaSum)
open Coin (Row)

namespace Figures
/-- The ratio of the factor for two cuts to the factor for one. -/
def widening : ℝ := cutFactor / Scores.cutFactor
/-- The terms of proofs/pingo.md with this ratio in `Z`, and with `s` as the sum over a block. -/
def lifted (t : Terms) (s : ℝ) : Bound.Terms := { t.toTerms with sBlock := s, Z := t.Z * widening ^ t.active }

lemma widening_eq : widening = (2 ^ 86 - 1) / (2 ^ 86 - 2) := by norm_num [widening, cutFactor, Scores.cutFactor, Scores.cut]
lemma one_le_widening (n : ℕ) : 1 ≤ widening ^ n := one_le_pow₀ (by rw [widening_eq]; norm_num)
lemma widening_le {n : ℕ} (h : n ≤ 17) : widening ^ n ≤ 1 + n * (1.000001 / 2 ^ 86) := by
  rw [widening_eq]; interval_cases n <;> norm_num

variable {t : Terms}
lemma core_eq (s : ℝ) : t.core = (lifted t s).core := by
  have : t.factor = (lifted t s).factor := by
    have c : Scores.cutFactor ≠ 0 := by linarith [one_le_cut]
    simp only [Terms.factor, Bound.Terms.factor, lifted, widening, mul_pow, ← pow_mul, div_pow]
    field_simp
  rw [Terms.core, this]; rfl

lemma outer_eq (s x : ℝ) :
    t.outer x = exp (t.α₁ * (0.51 * t.J * (t.Qs * (t.sBlock - s))) + (bits 5.9 - bits 9)) * (lifted t s).outer x := by
  rw [Terms.outer, Bound.Terms.outer, ← mul_assoc, ← exp_add]
  congr 2
  simp only [Bound.Terms.c₀, lifted]; ring

lemma up_5_9 : bits 5.9 ≤ 0.5359 / 2 ^ 5 := bits_up 5 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma low_5_9 : 0.5358 / 2 ^ 5 ≤ bits 5.9 := bits_low 5 10 9 (by norm_num) (by norm_num) (by norm_num)

/-- The loss on a row from two budgets: `B` for the term of proofs/pingo.md with no block, and `B'` for the blocks and the kept pieces. -/
lemma loss_split {x : (Row × Limits) × Printed × ℕ} (h : t.OnLine x) {c s B B' y : ℝ} (l : x.2.1.lack3 ≤ 999)
    (hc : 0.51 * (1 / 7.988) * (2 ^ 62 * sPool x.1.1) ≤ c) (hs : sBlock x.1.1 x.1.2 ≤ s)
    (b : Bound.Proof.Budget ((x.2.1.lack3 + 0.5) / 1000 + x.1.1.active * (2.00001 / 2 ^ 14)) x.1.1.active c x.2.2 B)
    (b' : x.2.2 * (0.51 * (1 / 7.988) * (2 ^ 64 * s)) + (0.5359 / 2 ^ 5 - 1 / 2 ^ 9) ≤ B' * 0.6931471803) (B0 : 0 ≤ B')
    (h0 : 0 ≤ t.advK + t.advST) (h1 : t.advK + t.advST ≤ y) (hy : bits 192 ≤ y) : t.outer t.core ≤ (2 : ℝ) ^ (B' + B) * y := by
  obtain ⟨⟨row, lack, -, ord⟩, ⟨s0, s1⟩, a⟩ := h
  have caps : t.Caps := ⟨row.caps.T, row.caps.active, row.caps.f, row.caps.Qh, row.caps.Qn, row.caps.Qp, row.caps.Qa, row.caps.Qs⟩
  have r := realCaps caps
  have Z : 1 ≤ t.Z := row.Z
  have J : t.J = Masks.J := row.J
  have act : (t.active : ℝ) = x.1.1.active := by exact_mod_cast row.sizes.2.2
  have w0 := one_le_widening t.active
  have w1 := widening_le (caps.active.trans caps.T)
  have q0 : (0 : ℝ) ≤ t.Qa := t.Qa.cast_nonneg
  have a0 : (0 : ℝ) ≤ t.active := t.active.cast_nonneg
  have on : (lifted t 0).OnRow x.1.1 := ⟨⟨caps.T, caps.active, caps.f, caps.Qh, caps.Qn, caps.Qp, caps.Qa, caps.Qs⟩, row.sizes,
    one_le_mul_of_one_le_of_one_le Z w0, J, row.sBlock, row.sPool, row.ηK, row.ΛK⟩
  replace lack : t.Qa * (t.Z - 1) ≤ (x.2.1.lack3 + 0.5) / 1000 := lack
  have hz : (lifted t 0).Qa * ((lifted t 0).Z - 1) + (lifted t 0).active * (lifted t 0).Qa * bits 86 ≤
      (x.2.1.lack3 + 0.5) / 1000 + x.1.1.active * (2.00001 / 2 ^ 14) := by
    have l' : (x.2.1.lack3 : ℝ) ≤ 999 := by exact_mod_cast l
    have u : t.Qa * t.Z * (widening ^ t.active - 1) ≤ (2 ^ 72 + 1) * (t.active * (1.000001 / 2 ^ 86)) :=
      mul_le_mul (by linarith [r.Qa]) (by linarith) (by linarith) (by norm_num)
    have v := mul_le_mul_of_nonneg_left r.Qa a0
    simp only [lifted, bits, bits_lit 86, ← act]
    linarith
  have J0 := J_nonneg
  have J1 := Masks.jValue.2.le
  have c₀ : (lifted t 0).c₀ ≤ c := by
    refine le_trans ?_ hc
    have := row.sPool.1; have := row.sPool.2; have := r.Qp
    simp only [Bound.Terms.c₀, lifted, mul_zero, zero_add, J] at *
    gcongr
  have base := loss_of (B := B) on hz ord c₀ (by simp only [lifted, a, act]; exact b) h0 h1 hy
  have o0 : 0 ≤ (lifted t 0).outer (lifted t 0).core := by
    have := (core_le on.caps on.Z hz ord on.ηK h0 h1 hy).1
    unfold Bound.Terms.outer; positivity
  rw [outer_eq 0, core_eq 0, rpow_add two_pos, mul_assoc _ _ y]
  refine mul_le_mul ?_ base o0 (by positivity)
  have u : t.α₁ * (0.51 * t.J * (t.Qs * (t.sBlock - 0))) ≤ x.2.2 * (0.51 * (1 / 7.988) * (2 ^ 64 * s)) := by
    have := r.Qs; have := s1.trans hs
    rw [a, J, sub_zero]; gcongr
  rw [rpow_def_of_pos two_pos, exp_le_exp, bits, bits, bits_lit 9]
  linarith [up_5_9, mul_le_mul_of_nonneg_left log_two_gt_d9.le B0]

lemma sBlock_le (ρ : Row) (L : Limits) :
    sBlock ρ L ≤ max ((ρ.T - ρ.f : ℕ) * (304.08 + L.sum : ℝ)) (ρ.T * (167.0405 + L.sum / 2 : ℝ)) / 4 ^ 43 := by
  rw [sBlock, proofSum_eq]; gcongr; exact halvedSum_le

lemma lines_eq : lines = [((Coin.rows[5], ⟨1020000, 529000, 16, 104⟩), ⟨155, 157, 41, 2670⟩, 2310),
    ((Coin.rows[8], ⟨765000, 434000, 15, 130⟩), ⟨194, 149, 53, 2000⟩, 1690),
    ((Coin.rows[9], ⟨669000, 399000, 15, 103⟩), ⟨196, 145, 56, 1750⟩, 1530)] := rfl

lemma lines_base : ∀ x ∈ lines, (x.1.1, x.2.1) ∈ Bound.lines := by
  intro x hx
  simp only [lines_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  exacts [List.getElem_mem (l := Bound.lines) (n := 5) (by decide), List.getElem_mem (l := Bound.lines) (n := 8) (by decide),
    List.getElem_mem (l := Bound.lines) (n := 9) (by decide)]

/-- The loss on a row, at any `y ≥ 2⁻¹⁹²` that bounds the sum of the advantages. -/
lemma loss_line {x} (hx : x ∈ lines) (h : t.OnLine x) {y : ℝ} (h0 : 0 ≤ t.advK + t.advST) (h1 : t.advK + t.advST ≤ y)
    (hy : bits 192 ≤ y) : t.outer t.core ≤ (2 : ℝ) ^ ((x.2.1.lost2 + 6 : ℝ) / 100) * y := by
  simp only [lines_eq, Coin.rows, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact (loss_split h (c := 0.377 / 2 ^ 22) (B := 0.36) (B' := 0.11) (by norm_num) (by norm_num [sPool, turns, kappaSum, keys_ne])
      (sBlock_le ..) (by norm_num [Bound.Proof.Budget]) (by norm_num) (by norm_num) h0 h1 hy).trans_eq (by norm_num)
  · exact (loss_split h (c := 0.763 / 2 ^ 22) (B := 0.454) (B' := 0.136) (by norm_num) (by norm_num [sPool, turns, kappaSum, keys_ne])
      (sBlock_le ..) (by norm_num [Bound.Proof.Budget]) (by norm_num) (by norm_num) h0 h1 hy).trans_eq (by norm_num)
  · exact (loss_split h (c := 1.065 / 2 ^ 22) (B := 0.4733) (B' := 0.1467) (by norm_num) (by norm_num [sPool, turns, kappaSum, keys_ne])
      (sBlock_le ..) (by norm_num [Bound.Proof.Budget]) (by norm_num) (by norm_num) h0 h1 hy).trans_eq (by norm_num)
end Figures

theorem loss : Loss := ⟨rfl, Figures.lines_base, fun _ hx _ h hy => Figures.loss_line hx h ((bits_pos _).le.trans hy) le_rfl hy⟩

end Pingo.Robust.Proof
