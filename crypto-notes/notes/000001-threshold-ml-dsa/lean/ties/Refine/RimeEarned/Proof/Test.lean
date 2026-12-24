import Refine.RimeEarned.Proof.Test.Power
import Refine.RimeEarned.Proof.Test.Range
/-! # The shift, the exponent, the test and the range test -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed
theorem exponent_spec (h : IsRow x ρ) (rest : Slice (Array I64 256#usize)) {X} (hX : Holds (ρ.l + ρ.k) rest.val X)
    (hb : ∀ p < 256 * (ρ.l + ρ.k), |X p| ≤ 2 ^ 29 * ρ.den ∧ |X p| ≤ 2 ^ 42) {c z} (hc : IsBall c z) (y n : Slice SignedPoly) {Y N}
    (hy : Holds ρ.l y.val Y ∧ Within (256 * ρ.l) (2 ^ 20) Y) (hn : Holds ρ.k n.val N ∧ Within ρ.nP (2 ^ 20) N) {u I} (hu : IsPlaces ρ u I) :
    test.exponent x rest c y n u ⦃ e => e.val = ρ.exponent X z Y N I ∧ |e.val| < 2 ^ 120 ⦄ :=
  Exact.exponent_val h rest hX hb hc y n hy hn hu
theorem in_range_spec (h : IsRow x ρ) (v : Slice (Array I64 256#usize)) {X} (hX : Holds (ρ.l + ρ.k) v.val X)
    (hb : Within (256 * (ρ.l + ρ.k)) (2 ^ 61) X) : test.in_range x v ⦃ r => r = true ↔ ρ.InRange X ⦄ :=
  Exact.in_range_val h v hX hb
theorem InRange.small (hρ : ρ ∈ rows) {X} (h : ρ.InRange X) : ∀ p < 256 * (ρ.l + ρ.k), |X p| ≤ 2 ^ 29 * ρ.den ∧ |X p| ≤ 2 ^ 42 := by
  intro p hp
  obtain ⟨v1, v2⟩ := Exact.variances ρ hρ
  have r1 := Exact.reach_le (rows_sizes ρ hρ) v1.2
  have r2 := Exact.reach_le (rows_sizes ρ hρ) v2.2
  by_cases c : p < 256 * ρ.l
  · have := h.1 p c; omega
  · have := h.2 (p - 256 * ρ.l) (by rw [Row.nP]; omega)
    rw [show 256 * ρ.l + (p - 256 * ρ.l) = p by omega] at this; omega
theorem squares_spec (w : Slice (Array I64 256#usize)) {n W} (hw : Holds n w.val W) (hn : n ≤ 15) (hb : Within (256 * n) (2 ^ 56) W) :
    test.squares w ⦃ r => r.val = ∑ p ∈ range (256 * n), W p ^ 2 ⦄ :=
  spec_mono (Exact.squares_mod w hw) fun _ hr => hr.exact <|
    (sum_le (β := 2 ^ 56 * 2 ^ 56) fun p hp => by rw [sq]; exact mul_le (hb p hp) (hb p hp)).trans_lt (by omega)
theorem weigh_spec (h : IsRow x ρ) (one zero two set : I128)
    (hb : |one.val| ≤ 2 ^ 108 ∧ |zero.val| ≤ 2 ^ 108 ∧ |two.val| ≤ 2 ^ 108 ∧ |set.val| ≤ 2 ^ 108) : test.weigh x one zero two set
      ⦃ r => r.val = ρ.b1 * one.val + ρ.bW * zero.val + ρ.bA * two.val + (ρ.bB - ρ.bA : ℕ) * set.val ⦄ := by
  have := h.sizes.b; have := h.sizes.W
  have k (b : ℕ) (hb : b ≤ 2 ^ 16) {y : ℤ} (hy : |y| ≤ 2 ^ 108) : |b * y| ≤ 2 ^ 124 :=
    (mul_le (α := 2 ^ 16) (β := 2 ^ 108) (by rw [abs_le]; omega) (by omega)).trans (by norm_num)
  have a := abs_le.1 (k ρ.b1 (by omega) hb.1); have b := abs_le.1 (k ρ.bW (by omega) hb.2.1)
  have c := abs_le.1 (k ρ.bA (by omega) hb.2.2.1); have d := abs_le.1 (k (ρ.bB - ρ.bA) (by omega) hb.2.2.2)
  refine spec_mono (Exact.weigh_mod h (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)) fun r hr => ?_
  rw [hr.exact (by rw [abs_lt]; omega)]; ring
theorem over_spec (d : U64) (hd : 0 < d.val) {inv} (hi : test.inverse d = ok inv) (a : U64) (h : a.val * d.val < 2 ^ 64) :
    test.over a inv ⦃ r => r.val = a.val / d.val ⦄ := by
  have e := Exact.inverse_val d hd
  rw [hi, spec_ok] at e
  exact Exact.over_val a inv hd e h
theorem inverse_returns' (d : U64) (hd : 0 < d.val) : ∃ inv, test.inverse d = ok inv :=
  (spec_imp_exists (Exact.inverse_val d hd)).imp fun _ h => h.1
end Refine.RimeEarned
