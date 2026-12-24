import Refine.Pingo.Proof.Shape.Roots
import Refine.PingoHelped.Proof.Low.ShapeConsts
import Refine.PingoHelped.Statement.Shape
import Refine.PingoHelped.Proof.Low.Rows
/-! # A passing rest at the roots -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Finset hiding val
open Real Matrix Common.Negacyclic _root_.Pingo _root_.Pingo.Coin _root_.Pingo.Relation _root_.Pingo.Squares _root_.Pingo.Scores.Proof
open _root_.Pingo.Scores _root_.Pingo.Scores.Fixed
open _root_.Glaze (Elt avg times Checked)
open _root_.Glaze.Proof
namespace Sh
open Refine.Pingo.Sh

variable (r : Row) (z : Fin 11 → Fin 256 → ℤ) (D : ℤ) (κ : Fin 128 → ℤ)

variable {r z D κ}
theorem variances_ge (hr : r ∈ PingoHelped.rows) : 64 * 1183 ^ 2 ≤ (variances r).1 ∧ 2 * 1200 ^ 2 ≤ (variances r).2 := by
  obtain ⟨a, b, -⟩ := widths r hr
  have a' := (Nat.cast_le (α := ℝ)).2 a; have b' := (Nat.cast_le (α := ℝ)).2 b
  simp only [variances]
  rw [Nat.cast_mul, Nat.cast_pow] at a'
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at b'
  simp only [Nat.cast_ofNat] at a' b'
  exact ⟨a', by linarith⟩
theorem dev_sq (hr : r ∈ PingoHelped.rows) (x : Part) (p : Fin 11) :
    (x.checked r).dev p ^ 2 = if p.val < 5 then (variances r).1 else (variances r).2 := by
  obtain ⟨a, b⟩ := variances_ge hr
  exact Real.sq_sqrt (by split_ifs <;> linarith)
theorem deviation (hr : r ∈ PingoHelped.rows) : dev r ≤ 0.17 := by
  have a : (r.Bt : ℝ) ≤ 720000 := by exact_mod_cast (widths r hr).2.2.2
  rw [dev, div_le_iff₀ (by linarith [varpi_ge])]; linarith [varpi_ge]
theorem near_of (hr : r ∈ PingoHelped.rows) (D0 : 0 < D) (hs : Spread r (shaped r z D)) : ∃ K γ, Near r z D (shaped r z D) K γ := by
  obtain ⟨v1, v2⟩ := variances_ge hr
  have hw := (rows_wide r hr).1
  have hB := deviation hr
  set x := partAt z D (shaped r z D) with ex
  have pass : x.Passes r := (passes_of_spread 0 hB hw D0 hs).2
  obtain ⟨room, -, -, small, -⟩ := room_proof r x pass
  set R := x.checked r with eR
  have Dp : (0 : ℝ) < D := by exact_mod_cast D0
  have d2 : ∀ p, R.dev p ^ 2 = variance r (decide (5 ≤ p.val)) := fun p => (dev_sq hr x p).trans (variance_cast r p).symm
  have poly : ∀ p, R.poly p = (D : ℝ)⁻¹ • lift (z p) := fun p => funext fun t => div_eq_inv_mul _ _
  have hϖ := varpi_ge
  set γ : Fin 128 → ℝ := fun t => gamma r z D (t.castLE (by omega))
  set kv : ℕ → ℝ := fun j => val (fun t => x.kappa t) j / varpi
  have eΓ : ∀ j, R.load j = val γ j := fun j => by
    have e : gamma r z D = ∑ p, (scale r D p)⁻¹ • mul (lift (z p)) (conj (lift (z p))) := funext fun t => by
      rw [gamma, Finset.sum_apply]; exact sum_congr rfl fun p _ => div_eq_inv_mul _ _
    have := value_whole' γ j
    rw [whole_of_conj conj_gamma, e, value_sum] at this
    simp only [value_smul, value_gram] at this
    rw [Checked.load]
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [poly, value_smul, norm_mul, d2, scale, ← Complex.ofReal_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1; field_simp
  have eκ : ∀ j, Glaze.value R.kappa j = kv j := fun j => by
    have := conj_value pass.1 j
    rw [← Complex.conj_eq_iff_re.1 this, value_kappa]
  have facts : ∀ j : Fin 256, 2⁻¹ ^ 10 ≤ kv j ∧ kv j ≤ 0.086 ∧ 0 ≤ val γ j ∧ val γ j ≤ 0.99 * kv j ^ 2 := fun j => by
    have a := pass.2.1 j; have b := room j; have c := pass.2.2.1 j
    have ω : 0.01 ≤ R.reserve := le_max_of_le_right (by
      have := (Nat.cast_le (α := ℝ)).2 (widths r hr).2.2.1
      rw [le_div_iff₀ (by linarith)]; simp only [variances]; push_cast at this ⊢; linarith)
    have ω1 : R.reserve < 1 := max_lt ((div_lt_one (by linarith)).2 (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
    rw [Checked.kappaSq, div_le_iff₀ (by linarith), eΓ] at c
    rw [eκ, Complex.ofReal_re] at a b c
    exact ⟨a, by linarith, eΓ j ▸ load_nonneg R j, c.trans (by nlinarith [sq_nonneg (kv j)])⟩
  set K : Fin 128 → ℝ := fun k => (kv k)⁻¹
  have at128 : ∀ k : Fin 128, 2⁻¹ ^ 10 ≤ kv k ∧ kv k ≤ 0.086 ∧ 0 ≤ val γ k ∧ val γ k ≤ 0.99 * kv k ^ 2 := fun k =>
    facts (k.castLE (by omega))
  have hK : ∀ k : Fin 128, 0 < kv k ∧ 11 ≤ K k ∧ K k ≤ 1024 ∧ val γ k * K k ^ 2 ≤ 0.99 ∧ val γ k ≤ 0.0075 := fun k => by
    obtain ⟨a, b, c, d⟩ := at128 k
    have p : 0 < kv k := lt_of_lt_of_le (by positivity) a
    refine ⟨p, (le_inv_comm₀ (by norm_num) p).2 (by linarith), (inv_le_comm₀ p (by norm_num)).2 (by linarith), ?_, by nlinarith⟩
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact d
  have γ0 : gamma r z D 0 ≤ 0.0075 := (passes_of_spread 0 hB hw D0 hs).1.trans (by norm_num)
  have hv : ∀ k : Fin 128, |atRoots x.kappa k - 2 ^ 120 * (varpi * kv k)| ≤ 2 ^ 25 := fun k => by
    have a := atRoots_near x.kappa k (M := 2 ^ 18) (by positivity) fun t _ => by exact_mod_cast (small hB t).le
    rw [show varpi * kv k = val (fun t => x.kappa t) k from mul_div_cancel₀ _ Squares.varpi_pos.ne']; exact a.trans_eq (by norm_num)
  have hi : ∀ k, |(inverseAt x.kappa k : ℝ) - 2 ^ 96 * K k| ≤ 2 := fun k => by
    have := inverse_near (k := kv k) (ϖ := varpi) (A := atRoots x.kappa k) (at128 k).1 (at128 k).2.1 hϖ (hv k)
    rwa [div_eq_mul_inv] at this
  refine ⟨K, fun k => val γ k, fun k => ⟨(hK k).2.1, (hK k).2.2.1, (at128 k).2.2.1, (hK k).2.2.2⟩, fun k => ?_, hi, load_floor hw D0 γ0,
    fun k => phi_near (hK k).2.1 (hK k).2.2.1 (at128 k).2.2.1 (hK k).2.2.2.1 (hi k) (load_floor hw D0 γ0 k), fun j => ?_⟩
  · rw [show varpi / K k = varpi * kv k from div_inv_eq_mul _ _]; exact hv k
  · obtain ⟨k, hk⟩ := fold_root j
    exact ⟨k, (eΓ j).trans (hk _), hk⟩

variable {K γ : Fin 128 → ℝ} (h : Near r z D κ K γ) (k : Fin 128)
include h
end Sh

end Refine.PingoHelped
