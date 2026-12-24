import Refine.Glaze.Statement.Parts.Errors
import Refine.Glaze.Proof.KeyCheck.Rows
import Refine.Glaze.Proof.Listed.Rows
import Refine.Glaze.Proof.Nonce.Near
/-! # A checked key lies in range -/
noncomputable section
namespace Refine.Glaze.Errors
open Aeneas Aeneas.Std Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (intProduct par)
open _root_.Glaze (Elt times value Checked avg)
open _root_.Glaze.Proof
open Rotation (Space vec)
open Nonce (Rest KeyIn Drawn real exactW centres)

theorem sum_near (a b : Elt) (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 ≤ ε) (h1 : ∑ e, b e ^ 2 ≤ A ^ 2) (h2 : ∑ e, (a e - b e) ^ 2 ≤ ε ^ 2) :
    ∑ e, a e ^ 2 ≤ (A + ε) ^ 2 := by
  have := KeyCheck.root_add univ b fun e => a e - b e
  simp only [add_sub_cancel] at this
  exact (Real.sqrt_le_iff.1 (this.trans (add_le_add (Real.sqrt_le_iff.2 ⟨hA, h1⟩) (Real.sqrt_le_iff.2 ⟨hε, h2⟩)))).2
theorem stored {a : R} {s c : ℤ} {A : ℝ} (hs : 1 ≤ s) (e : (c : ℝ) = A * 2 ^ 96) (h : ∑ e, real a (2 ^ 96 / s) e ^ 2 ≤ A ^ 2) :
    s ^ 2 * sq a.toList ≤ c ^ 2 := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [KeyCheck.sq_real, div_le_iff₀ (by positivity), div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  have : (s : ℝ) ^ 2 * sq a.toList ≤ c ^ 2 := by rw [e]; linarith
  exact_mod_cast this
theorem inverse_le (κ ι : Elt) (h : times ι = (times κ)⁻¹) (low : ∀ j, (2 : ℝ)⁻¹ ^ 10 ≤ (value κ j).re) : ∑ e, ι e ^ 2 ≤ (2 ^ 10) ^ 2 := by
  have one : times ι *ᵥ Pi.single 0 1 = ι := by ext k; simp [times]
  by_cases u : IsUnit (times κ).det
  · have e : times κ *ᵥ ι = Pi.single 0 1 := by rw [← one, mulVec_mulVec, h, mul_nonsing_inv _ u, one_mulVec]
    have a := sq_times κ ι
    rw [e, sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)] at a
    have b : avg (fun j => (2⁻¹ ^ 10) ^ 2 * ‖value ι j‖ ^ 2) ≤ avg fun j => ‖value κ j‖ ^ 2 * ‖value ι j‖ ^ 2 := avg_mono fun j =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((low j).trans (Complex.re_le_norm _)) 2) (sq_nonneg _)
    rw [avg_mul, avg_value_sq, ← a] at b
    norm_num at b ⊢
    linarith
  · rw [← one, h, nonsing_inv_apply_not_isUnit _ u]; simp
theorem ranged : Ranged := by
  intro row d t κ g φ hr D ρ' M' len s1 s2 e1 e2 e0 ok hφ ⟨_, _, ⟨ι, hι, n1⟩, n2⟩
  have S := sized (rows_hold hr) D
  obtain ⟨rin, -⟩ := KeyCheck.atRows.2 row d hr D
  have plain := KeyCheck.plain d rin
  obtain ⟨ins, m1, m2, -⟩ := Listed.atRows row d (.inl hr) D
  obtain ⟨-, -, -, -, low, -, -, lv⟩ := Listed.passes _ _ _ _ g (realScale d) ins len (by omega) ok m1 m2
  have same : d.var0 = d.var2 := S.wide.2.2.2.2.2.2 (by have := rows_plain hr; tauto)
  let ρ := KeyCheck.rowOf d
  let M := KeyCheck.model ρ t.x t.scale κ (realScale d) 0
  have eM : M'.load = M.load := by
    funext j
    simp only [M', M, ρ', ρ, Listed.model, KeyCheck.model, Checked.load, Listed.rowOf, KeyCheck.rowOf, same, ite_self]
    rfl
  change ρ.tau * avg M'.load + ρ.spread / 100 * Glaze.sd M'.load ≤ (d.b.val / realScale d) ^ 2 - _ at lv
  rw [eM] at lv
  change t.v₁ = (ρ.v₁.1.toNat, ρ.v₁.2.toNat) at e1
  change t.v₂ = (ρ.v₂.1.toNat, ρ.v₂.2.toNat) at e2
  change KeyIn ρ.l ρ.k t
  obtain ⟨-, -, sp, -, p1, p2, p3, p4⟩ := id plain
  have sc : (1 : ℝ) ≤ t.scale := by exact_mod_cast s1
  have v1 := S.draw.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have v2 := S.draw.2 (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  have vs := D.variances
  have sg := S.signers
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs
  dsimp only at v1 v2
  have a1 : ρ.v₁ = (d.var1.1.val - 16 ^ 2 * d.var1.2.val, d.var1.2.val) := rfl
  have a2 : ρ.v₂ = (d.var2.1.val - 16 ^ 2 * d.var2.2.val, d.var2.2.val) := rfl
  have var (j : ℕ) : 0 < (t.var ρ.l j).1 ∧ (t.var ρ.l j).1 < 2 ^ 35 ∧ 5 ≤ (t.var ρ.l j).2 ∧
      KeyCheck.weight ρ j = ((t.var ρ.l j).2 : ℝ) / (t.var ρ.l j).1 := by
    have cast (x : ℤ) (h : 0 < x) : ((x.toNat : ℕ) : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.le
    unfold Rest.var KeyCheck.weight
    rw [e0, ite_self]
    split_ifs
    · rw [e1, cast _ p1, cast _ p2]; rw [a1] at *; dsimp only at *; exact ⟨by omega, by omega, by omega, rfl⟩
    · rw [e2, cast _ p3, cast _ p4]; rw [a2] at *; dsimp only at *; exact ⟨by omega, by omega, by omega, rfl⟩
  have load : ∑ j ∈ range (ρ.l + ρ.k), (sq t.x[j]!.toList : ℝ) * (t.var ρ.l j).2 / (t.var ρ.l j).1 ≤ t.scale ^ 2 * 0.0006 := by
    have e : ∑ j ∈ range (ρ.l + ρ.k), (sq t.x[j]!.toList : ℝ) * (t.var ρ.l j).2 / (t.var ρ.l j).1 = t.scale ^ 2 * avg M.load := by
      rw [KeyCheck.load_mean plain, KeyCheck.exact, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [(var j).2.2.2, real, KeyCheck.product_zero]; field_simp
    have tau : (49 : ℝ) ≤ ρ.tau := by
      have : (49 : ℤ) ≤ ρ.tau := by show _ ≤ ((par (setOf d.format)).tau : ℤ); cases d.format <;> decide
      exact_mod_cast this
    have B : (row.b.val : ℝ) ≤ 1709 := by
      have := D.scale.1; have := S.scaled.2.2
      unfold multiplier at *
      exact_mod_cast (by omega : row.b.val ≤ 1709)
    have b1 := (abs_le.1 S.length).2
    have b0 : 0 ≤ d.b.val / realScale d := div_nonneg (by exact_mod_cast S.scaled.1.1) (le_trans (by norm_num) S.scale.1)
    have b2 : (d.b.val / realScale d) ^ 2 ≤ 0.171 ^ 2 := pow_le_pow_left₀ b0 (by linarith) 2
    have sd0 : 0 ≤ (ρ.spread : ℝ) / 100 * Glaze.sd M.load := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have m0 : 0 ≤ avg M.load := avg_nonneg fun j => sum_nonneg fun _ _ => by positivity
    have : avg M.load ≤ 0.0006 := by
      have := mul_le_mul_of_nonneg_right tau m0
      norm_num at *
      linarith
    rw [e]; gcongr
  refine ⟨len, ⟨s1, s2⟩, ?_, fun v hv => ?_, fun j hj => ?_, load.trans (by nlinarith), stored s1 (A := 2 ^ 10 + 2 ^ 10) (by norm_num)
    (sum_near _ ι _ _ (by norm_num) (by norm_num) (inverse_le _ _ hι low) n1),
    stored s1 (A := 2 ^ 20 + 2 ^ 17) (by norm_num) (sum_near _ φ _ _ (by norm_num) (by norm_num) ?_ n2), .inl e0⟩
  · have := S.draw.1
    rw [← D.format.1] at this
    rw [e1, e2]; exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [e1, a1]; dsimp only; omega
    · rw [e2, a2]; dsimp only; omega
    · rw [e0, e2, a2]; dsimp only; omega
  · obtain ⟨w1, w2, w3, -⟩ := var j
    have one := (single_le_sum (f := fun j => (sq t.x[j]!.toList : ℝ) * (t.var ρ.l j).2 / (t.var ρ.l j).1)
      (fun j _ => by have : (0 : ℝ) ≤ sq t.x[j]!.toList := by exact_mod_cast Nonce.sq_nonneg' _
                     positivity) (mem_range.2 hj)).trans load
    have x0 : (0 : ℝ) ≤ sq t.x[j]!.toList := by exact_mod_cast Nonce.sq_nonneg' _
    have w1 : (0 : ℝ) < (t.var ρ.l j).1 := by exact_mod_cast w1
    have w2 : ((t.var ρ.l j).1 : ℝ) ≤ 2 ^ 35 := by exact_mod_cast w2.le
    have w3 : (5 : ℝ) ≤ (t.var ρ.l j).2 := by exact_mod_cast w3
    rw [div_le_iff₀ w1] at one
    have q1 := mul_le_mul_of_nonneg_left w2 (sq_nonneg (t.scale : ℝ))
    have q2 := mul_le_mul_of_nonneg_left w3 x0
    have q3 := mul_nonneg (sq_nonneg (t.scale : ℝ)) w1.le
    constructor
    · have : (sq t.x[j]!.toList : ℝ) * (t.var ρ.l j).2 * 2 ^ 10 ≤ t.scale ^ 2 * (t.var ρ.l j).1 := by linarith
      exact_mod_cast this
    · have : (sq t.x[j]!.toList : ℝ) ≤ (t.scale * 2 ^ 11) ^ 2 := by nlinarith [sq_nonneg (t.scale : ℝ)]
      exact_mod_cast this
  · rw [← avg_value_sq, ← avg_const ((2 ^ 20) ^ 2)]
    refine avg_mono fun j => pow_le_pow_left₀ (norm_nonneg _) ((hφ j).trans ?_) 2
    have := pow_le_pow_left₀ (by positivity) (low j) 2
    unfold Checked.kappaSq
    refine (div_le_iff₀ (lt_of_lt_of_le (by positivity) this)).2 ?_
    norm_num at this ⊢
    linarith

end Refine.Glaze.Errors
