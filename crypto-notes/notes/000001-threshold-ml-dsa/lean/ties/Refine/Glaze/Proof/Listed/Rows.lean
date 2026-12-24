import Refine.Glaze.Proof.Listed.Model
import Refine.Glaze.Proof.Wide
/-! # The rows meet the premises of the check -/
noncomputable section
namespace Refine.Glaze.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (q)
open Mldsa (par)

instance (ρ : Row) : Decidable ρ.In := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
  fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
/-- The numbers of a row, from its printed line. -/
def printed (f : params.Format) (t bits d₁ d₂ d₀ B : ℤ) : Row :=
  let less (d : ℤ) : ℤ × ℤ := (12 * d ^ 2 - t * ((q - 1) / 2 ^ bits.toNat) ^ 2 - 16 ^ 2 * (12 * t), 12 * t)
  { l := (par (setOf f)).l, k := (par (setOf f)).k, tau := (par (setOf f)).tau, spread := Steering.spreadOf f, b := scaled B
    half := halfSquare B, v₁ := (d₁ ^ 2 - 16 ^ 2 * t, t), v₂ := less d₂, v₀ := less (if d₀ = 0 then d₂ else d₀), scale := scale B
    smooth := match f with | .MlDsa65 => 1183 | .MlDsa87 => 941 }
def Fine (ρ : Row) (m : ℤ) : Prop :=
  ρ.In ∧ (ρ.scale - 2 ^ 54) * (m * hi) ≤ 6 * 9 ^ 6 * 2 ^ 204 ∧ 6 * 9 ^ 6 * 2 ^ 204 ≤ (ρ.scale + 2 ^ 54) * (m * lo) ∧
  (2 * ρ.half - 2 ^ 10) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 ≤ (ρ.b * m * lo) ^ 2 * 2 ^ 64 ∧
  (ρ.b * m * hi) ^ 2 * 2 ^ 64 ≤ (2 * ρ.half + 2 ^ 10) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 ∧
  (16384 * ρ.v₁.1 ≤ 10 ^ 6 * (32 * ρ.smooth ^ 2 * ρ.v₁.2) ∨ 16384 * ρ.v₂.1 ≤ 10 ^ 6 * (1200 ^ 2 * ρ.v₂.2)) ∧ 1 ≤ m ∧ 2 ^ 14 ≤ ρ.b ∧ 2 ^ 52 ≤ ρ.half
instance (ρ m) : Decidable (Fine ρ m) := by unfold Fine; infer_instance
theorem fine {r} (h : IsListed r) :
    Fine (printed r.format r.signers.val r.cell_bits.val r.dev1.val r.dev2.val r.dev0.val r.b.val) (multiplier r.b.val) := by
  obtain ⟨a, e, m⟩ := h
  have t := Wide.tabled
  rw [Wide.Tabled, e, spec_ok] at t
  have : ∀ c ∈ a.val.map Wide.shown, Fine (printed c.1.1 c.2[3]! c.2[4]! c.2[5]! c.2[6]! c.2[7]! c.2[8]!) (multiplier c.2[8]!) := by
    rw [t]; decide +kernel
  exact this _ (List.mem_map_of_mem m)
theorem fine_plain {r} (h : IsRow r) :
    Fine (printed r.format r.signers.val r.cell_bits.val r.dev1.val r.dev2.val r.dev0.val r.b.val) (multiplier r.b.val) := by
  rcases h with ⟨a, e, m⟩ | ⟨a, e, m⟩ | ⟨a, e, m⟩
  · have : params.ROWS ⦃ a => ∀ r ∈ a.val,
        Fine (printed r.format r.signers.val r.cell_bits.val r.dev1.val r.dev2.val r.dev0.val r.b.val) (multiplier r.b.val) ⦄ := by
      have row : ∀ t n d1 d2 (b lv : I64) c p, |b.val| < 2 ^ 20 → |lv.val| < 2 ^ 20 → params.row65 t n d1 d2 b lv c p ⦃ r =>
          r.format = .MlDsa65 ∧ r.signers.val = t.val ∧ r.cell_bits.val = 10 ∧ r.dev1.val = d1.val ∧ r.dev2.val = d2.val ∧
          r.dev0.val = 0 ∧ r.b.val = b.val * 10 ⦄ := by
        intro t n d1 d2 b lv c p h1 h2
        have := abs_lt.1 h1
        have := abs_lt.1 h2
        unfold params.row65
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        simp [ex]
      unfold params.ROWS
      iterate 12 (refine spec_bind (row _ _ _ _ _ _ _ _ (by decide) (by decide)) fun _ ⟨_, _, _, _, _, _, _⟩ => ?_)
      simp only [spec_ok, Array.make, Array.from_val, List.forall_mem_cons, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, *]
      simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
      decide +kernel
    rw [e] at this
    exact (spec_ok _).1 this r m
  · unfold params.ROWS_87 params.row87 at e
    simp only [bind_tc_ok, ok.injEq] at e
    subst e
    revert r
    simp only [Array.make, Array.from_val, List.forall_mem_cons, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel
  · unfold params.ROWS_65_GROUPS params.row65_cells11 at e
    simp only [bind_tc_ok, ok.injEq] at e
    subst e
    revert r
    simp only [Array.make, Array.from_val, List.forall_mem_cons, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel

theorem fine_row {r d} (hr : IsRow r ∨ IsListed r) (D : Derives r d) : Fine (rowOf d) d.m0.val := by
  have F := hr.elim fine_plain fine
  obtain ⟨⟨fm, -, cell⟩, ⟨em, es, eb, -⟩, ⟨eh, -⟩, -, vs, v0⟩ := D
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs v0
  have e : printed r.format r.signers.val r.cell_bits.val r.dev1.val r.dev2.val r.dev0.val r.b.val = rowOf d := by
    simp only [printed, rowOf, KeyCheck.rowOf, fm, es, eb, eh, vs.1.1, vs.1.2, vs.2.1, vs.2.2, v0.1, v0.2, cell, Int.toNat_natCast]
    rfl
  rwa [e, ← em] at F

set_option exponentiation.threshold 300 in
theorem atRows : AtRows := by
  intro r d hr D S
  obtain ⟨h, m1, m2, m4, m5, m6, m0, -⟩ := fine_row hr D
  have p := log_pos
  have m0 : (1 : ℝ) ≤ d.m0.val := by exact_mod_cast m0
  refine ⟨h, ?_, ?_, fun x D κ => ?_⟩
  · have c1 : ((d.scale.val : ℝ) - 2 ^ 54) * (d.m0.val * hi) ≤ 6 * 9 ^ 6 * 2 ^ 204 := by exact_mod_cast m1
    have c2 : (6 * 9 ^ 6 * 2 ^ 204 : ℝ) ≤ (d.scale.val + 2 ^ 54) * (d.m0.val * lo) := by exact_mod_cast m2
    have s0 : (2 ^ 82 : ℝ) ≤ d.scale.val := by exact_mod_cast h.numbers.2.2.2.2.1
    have t := between (a := d.m0.val) (by positivity)
    have t1 := mul_le_mul_of_nonneg_left t.1 (show (0 : ℝ) ≤ d.scale.val + 2 ^ 54 by linarith)
    have t2 := mul_le_mul_of_nonneg_left t.2 (show (0 : ℝ) ≤ d.scale.val - 2 ^ 54 by linarith)
    have y : 0 < d.m0.val * Real.log 2 := by positivity
    have a : (d.scale.val : ℝ) / 2 ^ 64 - 1 / 2 ^ 10 ≤ S := (le_div_iff₀ y).2 (by linarith)
    have b : S ≤ (d.scale.val : ℝ) / 2 ^ 64 + 1 / 2 ^ 10 := (div_le_iff₀ y).2 (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have b0 : (0 : ℝ) ≤ d.b.val := by exact_mod_cast h.numbers.1
    have c1 : (2 * (d.half_b2.val : ℝ) - 2 ^ 10) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 ≤ (d.b.val * d.m0.val * lo) ^ 2 * 2 ^ 64 := by
      exact_mod_cast m4
    have c2 : ((d.b.val : ℝ) * d.m0.val * hi) ^ 2 * 2 ^ 64 ≤ (2 * d.half_b2.val + 2 ^ 10) * (6 * 9 ^ 6) ^ 2 * 2 ^ 280 := by
      exact_mod_cast m5
    have t := between (a := d.b.val * d.m0.val) (by positivity)
    have l0 : (0 : ℝ) ≤ lo := by norm_num [lo]
    have t1 := pow_le_pow_left₀ (by positivity) t.1 2
    have t2 := pow_le_pow_left₀ (by positivity) t.2 2
    rw [show d.b.val / S = d.b.val * d.m0.val * Real.log 2 / (6 * 9 ^ 6) by simp only [S, realScale]; field_simp, div_pow, abs_le]
    rw [mul_pow _ (2 ^ 140 : ℝ)] at t1 t2
    constructor <;> linarith
  · obtain ⟨⟨-, a⟩, -, -, b⟩ := h.real
    rcases m6 with c | c
    · have c : 16384 * ((rowOf d).v₁.1 : ℝ) ≤ 10 ^ 6 * (32 * (rowOf d).smooth ^ 2 * (rowOf d).v₁.2) := by exact_mod_cast c
      exact le_max_of_le_left (by rw [div_div_eq_mul_div, le_div_iff₀ a]; linarith)
    · have c : 16384 * ((rowOf d).v₂.1 : ℝ) ≤ 10 ^ 6 * (1200 ^ 2 * (rowOf d).v₂.2) := by exact_mod_cast c
      exact le_max_of_le_right (by rw [div_div_eq_mul_div, le_div_iff₀ b]; linarith)

end Refine.Glaze.Listed
