import Refine.Glaze.Statement.GameParts
import Refine.Glaze.Proof.Parts.Rows
/-! # The numbers of the rows -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
open Aeneas Aeneas.Std Aeneas.Std.WP Result glaze

/-- The numbers of a line are the roundings that the game takes, with ln 2 between lo and hi over 2^140. -/
def Near (x : Line) (ρ : Row) : Prop :=
  let m := multiplier x.b
  let b := scaled x.b
  let h := Glaze.units (halfSquare x.b)
  let L := Glaze.units (x.level * 2 ^ 64 / 1000)
  let C : ℤ := 6 * 9 ^ 6
  (ρ.T, ρ.N, ρ.chain, ρ.K) = (x.signers, x.n, x.chain, x.block) ∧ (x.dev1 = ρ.dev₁ ∧ x.dev2 = ρ.dev₂) ∧ m = ρ.m₀ ∧ 1 ≤ m ∧ 0 ≤ b ∧ 1 ≤ L ∧
  (b * 1000 * m * hi ≤ C * ρ.bt * 2 ^ 140 ∧ C * ρ.bt * 2 ^ 140 < (b + 1) * 1000 * m * lo) ∧
  ((2 * h - 1) * C ^ 2 * 2 ^ 140 ≤ (b * m) ^ 2 * (3 * 2 ^ 37) * lo ∧ (b * m) ^ 2 * (3 * 2 ^ 37) * hi < (2 * h + 1) * C ^ 2 * 2 ^ 140) ∧
  ((2 * L - 1) * 100 * hi ≤ 2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 ∧ 2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 < (2 * L + 1) * 100 * lo)
instance (x ρ) : Decidable (Near x ρ) := by unfold Near; dsimp only; infer_instance

theorem rows_near : params.ROWS ⦃ a => ∀ r ∈ a.val, ∃ ρ ∈ rows, Near (lineOf r) ρ ⦄ := by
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

/-- A value in nats rounds to z units. -/
theorem units_eq {x : ℝ} {z : ℤ} (h1 : (2 * z - 1) * Real.log 2 ≤ 2 * x * (3 * 2 ^ 37)) (h2 : 2 * x * (3 * 2 ^ 37) < (2 * z + 1) * Real.log 2) :
    Glaze.Game.units x = z := by
  have p := log_pos
  rw [Glaze.Game.units, round_eq_iff, Glaze.unit, div_div_eq_mul_div]
  exact ⟨by rw [le_div_iff₀ p]; linarith, by rw [div_lt_iff₀ p]; linarith⟩
theorem window_eq : Row.window = 2081966214290 := by
  have a := (between (a := 2 * 2081966214290 - 1) (by norm_num)).2
  have b := (between (a := 2 * 2081966214290 + 1) (by norm_num)).1
  norm_num [lo, hi] at a b
  exact units_eq (by push_cast; linarith) (by push_cast; linarith)

theorem sameRows : SameRows := by
  intro a e r hr
  have near := rows_near
  rw [e, spec_ok] at near
  obtain ⟨ρ, hρ, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := near r hr
  obtain ⟨s1, s2, s3, -⟩ := (rows_hold (.inl ⟨a, e, hr⟩)).1
  simp only [lineOf] at s1 s2 s3 n1 n2 n3 n4 n5 n6 n7 n8 n9
  refine spec_mono (derive_spec r (rows_hold (.inl ⟨a, e, hr⟩)).printed) fun d D => ?_
  obtain ⟨-, ⟨em, -, eb, -⟩, ⟨-, eh⟩, ⟨eL, eW, -⟩, -⟩ := D
  simp only [← em, ← eb, ← eh, ← eL] at n3 n4 n5 n6 n7 n8 n9
  have p := log_pos
  have m1 : (1 : ℝ) ≤ d.m0.val := by exact_mod_cast n4
  have b0 : (0 : ℝ) ≤ d.b.val := by exact_mod_cast n5
  have L1 : (1 : ℝ) ≤ d.level.val := by exact_mod_cast n6
  have sc : ρ.scale = 9 ^ 6 * 6 / (d.m0.val * Real.log 2) := by rw [Row.scale, n3]; norm_cast
  have mp : 0 < d.m0.val * Real.log 2 := by positivity
  have vb : d.b.val = ρ.b := by
    have c1 : (d.b.val : ℝ) * 1000 * d.m0.val * hi ≤ 6 * 9 ^ 6 * ρ.bt * 2 ^ 140 := by exact_mod_cast n7.1
    have c2 : (6 * 9 ^ 6 * ρ.bt * 2 ^ 140 : ℝ) < (d.b.val + 1) * 1000 * d.m0.val * lo := by exact_mod_cast n7.2
    have a := (between (a := d.b.val * 1000 * d.m0.val) (by positivity)).2
    have b := (between (a := (d.b.val + 1) * 1000 * d.m0.val) (by positivity)).1
    rw [Row.b, eq_comm, Int.floor_eq_iff, sc, div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  have vh : d.half_b2_units.val = ρ.half := by
    have c1 : (2 * d.half_b2_units.val - 1 : ℝ) * (6 * 9 ^ 6) ^ 2 * 2 ^ 140 ≤ (d.b.val * d.m0.val) ^ 2 * (3 * 2 ^ 37) * lo := by
      exact_mod_cast n8.1
    have c2 : ((d.b.val : ℝ) * d.m0.val) ^ 2 * (3 * 2 ^ 37) * hi < (2 * d.half_b2_units.val + 1) * (6 * 9 ^ 6) ^ 2 * 2 ^ 140 := by
      exact_mod_cast n8.2
    have a := between (a := (d.b.val * d.m0.val) ^ 2 * (3 * 2 ^ 37)) (by positivity)
    have e : 2 * ((d.b.val / ρ.scale) ^ 2 / 2) * (3 * 2 ^ 37) =
        (d.b.val * d.m0.val) ^ 2 * (3 * 2 ^ 37) * Real.log 2 / (6 * 9 ^ 6) ^ 2 * Real.log 2 := by rw [sc]; field_simp
    rw [Row.half, Row.B, ← vb, eq_comm]
    refine units_eq (e ▸ mul_le_mul_of_nonneg_right ?_ p.le) (e ▸ mul_lt_mul_of_pos_right ?_ p)
    · rw [le_div_iff₀ (by positivity)]; linarith [a.1]
    · rw [div_lt_iff₀ (by positivity)]; linarith [a.2]
  have vL : d.level.val = ρ.start := by
    have c1 : (2 * d.level.val - 1 : ℝ) * 100 * hi ≤ 2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 := by exact_mod_cast n9.1
    have c2 : (2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 : ℝ) < (2 * d.level.val + 1) * 100 * lo := by exact_mod_cast n9.2
    have a := (between (a := (2 * d.level.val - 1) * 100) (by linarith)).2
    have b := (between (a := (2 * d.level.val + 1) * 100) (by linarith)).1
    exact (units_eq (by linarith) (by linarith)).symm
  have vW : d.window.val = Row.window := by rw [eW, window_eq]; decide +kernel
  refine ⟨ρ, hρ, n1, n2.1, n2.2, n3, vb, vh, vL, vW, ?_⟩
  rw [Row.far, ← vL, ← vW, vW, window_eq]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]

end Refine.Glaze.Play
