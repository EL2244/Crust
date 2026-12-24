import Refine.Glaze.Proof.KeyCheck.Model
import Refine.Glaze.Proof.Parts.Rows
/-! # The rows meet the premises of the check -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (q)

def More (x : Line) : Prop :=
  let y := scaled x.b * multiplier x.b
  let h := halfSquare x.b
  4352 * (x.signers : ℤ) ≤ x.dev1 ^ 2 ∧ 4352 * (12 * (x.signers : ℤ)) ≤ 12 * x.dev2 ^ 2 - x.signers * ((q - 1) / 2 ^ x.bits) ^ 2 ∧
  |h| < 2 ^ 100 ∧ (2 * h - 2 ^ 34) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 ≤ (y * lo) ^ 2 * 2 ^ 64 ∧
  (y * hi) ^ 2 * 2 ^ 64 ≤ (2 * h + 2 ^ 34) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 ∧
  (32 * (if x.l = 5 then 1183 else 941) ^ 2 + 256) * (x.signers : ℤ) < x.dev1 ^ 2 ∧
  (1200 ^ 2 + 256) * (12 * (x.signers : ℤ)) < 12 * x.dev2 ^ 2 - x.signers * ((q - 1) / 2 ^ x.bits) ^ 2 ∧
  (16384 * (x.dev1 ^ 2 - 256 * x.signers) ≤ 1000000 * (32 * (if x.l = 5 then 1183 else 941) ^ 2) * (x.signers : ℤ) ∨
    16384 * (12 * x.dev2 ^ 2 - x.signers * ((q - 1) / 2 ^ x.bits) ^ 2 - 256 * (12 * x.signers)) ≤ 1000000 * 1200 ^ 2 * (12 * (x.signers : ℤ))) ∧
  100 ≤ x.b
instance (x : Line) : Decidable (More x) := by unfold More; dsimp only; infer_instance
theorem rows_more {r : params.Row} (h : IsRow r) : More (lineOf r) := by
  rcases h with ⟨a, e, m⟩ | ⟨a, e, m⟩ | ⟨a, e, m⟩
  · have : params.ROWS ⦃ a => ∀ r ∈ a.val, More (lineOf r) ⦄ := by
      have row : ∀ t n d1 d2 (b lv : I64) c p, |b.val| < 2 ^ 20 → |lv.val| < 2 ^ 20 → params.row65 t n d1 d2 b lv c p ⦃ r =>
          lineOf r = ⟨5, 6, t.val, n.val, t.val, 10, c.val, p.val, d1.val, d2.val, b.val * 10, lv.val * 10⟩ ⦄ := by
        intro t n d1 d2 b lv c p h1 h2
        have := abs_lt.1 h1
        have := abs_lt.1 h2
        unfold params.row65
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        simp only [lineOf, ex, ey]; rfl
      unfold params.ROWS
      iterate 12 (refine spec_bind (row _ _ _ _ _ _ _ _ (by decide) (by decide)) fun _ _ => ?_)
      simp only [spec_ok, Array.make, Array.from_val, List.forall_mem_cons, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, *]
      simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
      decide +kernel
    rw [e] at this
    exact (spec_ok _).1 this r m
  · unfold params.ROWS_87 params.row87 at e
    simp only [bind_tc_ok, ok.injEq] at e
    subst e
    revert r
    simp only [Array.make, Array.from_val, List.forall_mem_cons, lineOf, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel
  · unfold params.ROWS_65_GROUPS params.row65_cells11 at e
    simp only [bind_tc_ok, ok.injEq] at e
    subst e
    revert r
    simp only [Array.make, Array.from_val, List.forall_mem_cons, lineOf, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel

set_option exponentiation.threshold 300 in
theorem atRows : AtRows := by
  refine ⟨plain, fun r d hr D => ?_⟩
  have S := sized (rows_hold hr) D
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, -⟩ := rows_more hr
  obtain ⟨⟨fm, -, cell⟩, ⟨em, -, eb, -⟩, ⟨eh, -⟩, -, vs, -⟩ := D
  simp only [lineOf, ← em, ← eb, ← eh, ← cell] at m1 m2 m3 m4 m5 m6 m7 m8
  have b0 := S.scaled.1.1
  refine ⟨⟨b0, S.scaled.1.2.1, m3, fun v hv => ?_⟩, ?_, ?_⟩
  · have := S.draw.2 v hv
    rw [vs] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> dsimp only at this ⊢ <;> omega
  · have p := log_pos
    have m0 : (1 : ℝ) ≤ d.m0.val := by exact_mod_cast S.scaled.2.1
    have b0 : (0 : ℝ) ≤ d.b.val := by exact_mod_cast b0
    have c1 : (2 * (d.half_b2.val : ℝ) - 2 ^ 34) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 ≤ (d.b.val * d.m0.val * lo) ^ 2 * 2 ^ 64 := by
      exact_mod_cast m4
    have c2 : ((d.b.val : ℝ) * d.m0.val * hi) ^ 2 * 2 ^ 64 ≤ (2 * d.half_b2.val + 2 ^ 34) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 := by
      exact_mod_cast m5
    have t := between (a := d.b.val * d.m0.val) (by positivity)
    have l0 : (0 : ℝ) ≤ lo := by norm_num [lo]
    have t1 := pow_le_pow_left₀ (by positivity) t.1 2
    have t2 := pow_le_pow_left₀ (by positivity) t.2 2
    rw [show d.b.val / realScale d = d.b.val * d.m0.val * Real.log 2 / (6 * 9 ^ 6) by rw [realScale]; field_simp, div_pow, abs_le]
    rw [mul_pow _ (2 ^ 140 : ℝ)] at t1 t2
    constructor <;> linarith
  · have t : (5 : ℤ) ≤ r.signers.val := by have := S.signers; omega
    simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := vs
    have key {x c y : ℤ} (hy : 0 < y) (hc : 0 ≤ c) (h : (c + 256) * y < x) :
        0 ≤ (c : ℝ) / (((x - 16 ^ 2 * y : ℤ) : ℝ) / y) ∧ (c : ℝ) / (((x - 16 ^ 2 * y : ℤ) : ℝ) / y) < 1 := by
      have hy : (0 : ℝ) < y := by exact_mod_cast hy
      have hc : (0 : ℝ) ≤ c := by exact_mod_cast hc
      have h : ((c : ℝ) + 256) * y < x := by exact_mod_cast h
      have l : (c : ℝ) < ((x - 16 ^ 2 * y : ℤ) : ℝ) / y := by rw [lt_div_iff₀ hy]; push_cast; linarith
      exact ⟨div_nonneg hc (hc.trans l.le), (div_lt_one (hc.trans_lt l)).2 l⟩
    have low {x c y : ℤ} (hy : 0 < y) (hc : 0 ≤ c) (h : (c + 256) * y < x) (l : 16384 * (x - 256 * y) ≤ 1000000 * c * y) :
        (0.128 : ℝ) ^ 2 ≤ (c : ℝ) / (((x - 16 ^ 2 * y : ℤ) : ℝ) / y) := by
      have hy : (0 : ℝ) < y := by exact_mod_cast hy
      have hc : (0 : ℝ) ≤ c := by exact_mod_cast hc
      have h : ((c : ℝ) + 256) * y < x := by exact_mod_cast h
      have l : 16384 * ((x : ℝ) - 256 * y) ≤ 1000000 * c * y := by exact_mod_cast l
      push_cast
      rw [div_div_eq_mul_div, le_div_iff₀ (by nlinarith)]
      linarith
    have l2 := low (y := d.var2.2.val) (x := d.var2.1.val) (c := 1200 ^ 2) (by omega) (by norm_num) (by rw [b1, b2]; exact m7)
    have m8 : 16384 * (r.dev1.val ^ 2 - 256 * r.signers.val) ≤
        1000000 * (32 * (if (Mldsa.par (setOf r.format)).l = 5 then 1183 else 941) ^ 2) * (r.signers.val : ℤ) ∨ _ := m8
    rw [← a1, ← b1, ← b2, ← a2] at m8
    have k2 := key (y := d.var2.2.val) (x := d.var2.1.val) (c := 1200 ^ 2) (by omega) (by norm_num) (by rw [b1, b2]; exact m7)
    have m6 : (32 * (if (Mldsa.par (setOf r.format)).l = 5 then 1183 else 941) ^ 2 + 256) * (r.signers.val : ℤ) < r.dev1.val ^ 2 := m6
    unfold reserve rowOf
    dsimp only
    rw [fm]
    generalize r.format = f at m6 m8 ⊢
    cases f
    · have k1 := key (y := d.var1.2.val) (x := d.var1.1.val) (c := 32 * 1183 ^ 2) (by omega) (by norm_num) (by rw [a1, a2]; exact m6)
      have l1 := low (y := d.var1.2.val) (x := d.var1.1.val) (c := 32 * 1183 ^ 2) (by omega) (by norm_num) (by rw [a1, a2]; exact m6)
      have l := m8.imp l1 l2
      push_cast at k1 k2 l ⊢
      rw [show (1200 : ℝ) ^ 2 = 1440000 by norm_num, show (32 : ℝ) * 1183 ^ 2 = 44783648 by norm_num]
      exact ⟨le_max_of_le_left k2.1, max_lt k2.2 k1.2, le_max_iff.2 l.symm⟩
    · have k1 := key (y := d.var1.2.val) (x := d.var1.1.val) (c := 32 * 941 ^ 2) (by omega) (by norm_num) (by rw [a1, a2]; exact m6)
      have l1 := low (y := d.var1.2.val) (x := d.var1.1.val) (c := 32 * 941 ^ 2) (by omega) (by norm_num) (by rw [a1, a2]; exact m6)
      have l := m8.imp l1 l2
      push_cast at k1 k2 l ⊢
      rw [show (1200 : ℝ) ^ 2 = 1440000 by norm_num, show (32 : ℝ) * 941 ^ 2 = 28335392 by norm_num]
      exact ⟨le_max_of_le_left k2.1, max_lt k2.2 k1.2, le_max_iff.2 l.symm⟩

end Refine.Glaze.KeyCheck
