import Graupel.Proof.GLawGSrcPair
import Graupel.Proof.GLawGSrcS1
import Graupel.Proof.GLawGVGModelSpec
import Graupel.Proof.GLawGVSPair
open Graupel.Rejection.Abstract

open Finset

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Mldsa.LawG.VG.Mask
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (srcS1)

noncomputable def φ2 (β : ℝ) (s t : Bool) : ℝ := 1 - β + 4 * β * (if s = true ∧ t = true then 1 else 0)
noncomputable def φ1 (β : ℝ) (s : Bool) : ℝ := 1 - β + 2 * β * (if s = true then 1 else 0)
noncomputable def k1 (β : ℝ) (s t : Bool) : ℝ := φ2 β s t / (2 * φ1 β s)

variable {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1)
include h0 h1

lemma φ1_pos (s : Bool) : 0 < φ1 β s := by unfold φ1; split <;> nlinarith
lemma φ2_nonneg (s t : Bool) : 0 ≤ φ2 β s t := by unfold φ2; split <;> nlinarith
lemma k1_nonneg (s t : Bool) : 0 ≤ k1 β s t :=
  div_nonneg (φ2_nonneg h0 h1 s t) (by have := φ1_pos h0 h1 s; positivity)
lemma k1_sum (s : Bool) : k1 β s true + k1 β s false = 1 := by
  have := (φ1_pos h0 h1 s).ne'
  unfold k1
  rw [← add_div, div_eq_one_iff_eq (by positivity)]
  cases s <;> simp [φ2, φ1] <;> ring
lemma φ2_eq (s t : Bool) : φ2 β s t = φ1 β s * (2 * k1 β s t) := by
  have := (φ1_pos h0 h1 s).ne'
  unfold k1; field_simp
lemma k1_diff (s : Bool) : 0 ≤ k1 β s true - k1 β s false ∧ k1 β s true - k1 β s false ≤ 2 * β := by
  have hp := φ1_pos h0 h1 s
  unfold k1
  rw [← sub_div, div_le_iff₀ (by positivity)]
  refine ⟨div_nonneg ?_ (by positivity), ?_⟩ <;> cases s <;> simp [φ2, φ1] <;> nlinarith

variable {J P0 : Type} [Fintype J] [DecidableEq J] [Fintype P0] [DecidableEq P0]

omit h0 h1 in
abbrev Pr (J P0 : Type) := (J × (Fin 12 × Bool)) ⊕ P0
omit h0 h1 in
abbrev Mk := Fin 12 → Bool × Bool

omit h0 h1 in
noncomputable def κ (β : ℝ) (j : J) (ε : Pr J P0 × Bool → Bool) (μ : Mk) : ℝ :=
  ∏ i, k1 β (ε (Sum.inl (j, (i, false)), false)) (μ i).1 *
    k1 β (ε (Sum.inl (j, (i, true)), false)) (μ i).2

omit h0 h1 in
lemma sum_prod (f : Fin 12 → Bool × Bool → ℝ) : ∑ μ : Mk, ∏ i, f i (μ i) = ∏ i, ∑ x, f i x := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]

lemma κ_sum (j : J) (ε : Pr J P0 × Bool → Bool) : ∑ μ, κ β j ε μ = 1 := by
  unfold κ
  rw [sum_prod fun i x => k1 β (ε (Sum.inl (j, (i, false)), false)) x.1 *
    k1 β (ε (Sum.inl (j, (i, true)), false)) x.2]
  refine prod_eq_one fun i _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add, k1_sum h0 h1, mul_one]

theorem mask_bias (hβ : 4 * β ^ 2 ≤ 1) (j : J) (ε : Pr J P0 × Bool → Bool) (lam : Fin 12 → Bool) :
    |∑ μ : Mk, κ β j ε μ * ∏ i, (if ((μ i).1 == (μ i).2) = lam i then (1 : ℝ) else 0) - 1 / 2 ^ 12| ≤
      ((1 + 4 * β ^ 2) ^ 12 - 1) / 2 ^ 12 := by
  let a : Fin 12 → ℝ := fun i => 2 * ∑ x : Bool × Bool,
    k1 β (ε (Sum.inl (j, (i, false)), false)) x.1 * k1 β (ε (Sum.inl (j, (i, true)), false)) x.2 *
      (if (x.1 == x.2) = lam i then (1 : ℝ) else 0)
  have e : ∑ μ : Mk, κ β j ε μ * ∏ i, (if ((μ i).1 == (μ i).2) = lam i then (1 : ℝ) else 0) =
      (∏ i, a i) / 2 ^ 12 := by
    unfold κ
    simp only [← prod_mul_distrib]
    rw [sum_prod fun i x => k1 β (ε (Sum.inl (j, (i, false)), false)) x.1 *
      k1 β (ε (Sum.inl (j, (i, true)), false)) x.2 * (if (x.1 == x.2) = lam i then (1 : ℝ) else 0)]
    simp only [a, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    field_simp
  have ha : ∀ i ∈ (univ : Finset (Fin 12)), 1 - 4 * β ^ 2 ≤ a i ∧ a i ≤ 1 + 4 * β ^ 2 := fun i _ => by
    obtain ⟨d1, d2⟩ := k1_diff h0 h1 (ε (Sum.inl (j, (i, false)), false))
    obtain ⟨d3, d4⟩ := k1_diff h0 h1 (ε (Sum.inl (j, (i, true)), false))
    have s1 := k1_sum h0 h1 (ε (Sum.inl (j, (i, false)), false))
    have s2 := k1_sum h0 h1 (ε (Sum.inl (j, (i, true)), false))
    have m0 := mul_nonneg d1 d3
    have m1 := mul_le_mul d2 d4 d3 (by linarith)
    simp only [a, Fintype.sum_prod_type, Fintype.sum_bool]
    generalize k1 β (ε (Sum.inl (j, (i, false)), false)) true = p at *
    generalize k1 β (ε (Sum.inl (j, (i, false)), false)) false = p' at *
    generalize k1 β (ε (Sum.inl (j, (i, true)), false)) true = q at *
    generalize k1 β (ε (Sum.inl (j, (i, true)), false)) false = q' at *
    obtain rfl : p' = 1 - p := by linarith
    obtain rfl : q' = 1 - q := by linarith
    cases lam i <;> simp <;> constructor <;> nlinarith
  have hd := Ad.SrcB.prod_dev (by linarith) (by nlinarith) (by nlinarith) ha
  rw [card_univ, Fintype.card_fin] at hd
  rw [e, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12)]
  refine div_le_div_of_nonneg_right (hd.trans (max_le le_rfl ?_)) (by positivity)
  have b1 := one_add_mul_le_pow (a := -(4 * β ^ 2)) (by linarith) 12
  have b2 := one_add_mul_le_pow (a := 4 * β ^ 2) (by nlinarith) 12
  rw [← sub_eq_add_neg] at b1
  push_cast at b1 b2
  linarith

omit h0 h1 in
theorem bias_num : (1 + 4 * (1 / 769 ^ 3 : ℝ) ^ 2) ^ 12 - 1 ≤ 17 / 2 ^ 56 ∧
    (17 / 2 ^ 56 : ℝ) ≤ 24 / 10 ^ 17 := by norm_num

noncomputable def σm : Signs (Pr J P0 × Bool) :=
  Ad.SrcB.law (Equiv.refl _)
    (fun p s => Sum.elim (fun _ => φ1 β (s false)) (fun _ => φ2 β (s false) (s true)) p)
    (fun p s => by cases p; exacts [(φ1_pos h0 h1 _).le, φ2_nonneg h0 h1 _ _])
    (fun p => by
      unfold average
      rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
      cases p <;> simp [Fintype.sum_prod_type, φ1, φ2, Equiv.boolArrowEquivProd] <;> ring)

omit h0 h1 in
def sub (ε : Pr J P0 × Bool → Bool) (μ : J → Mk) : Pr J P0 × Bool → Bool
  | (Sum.inl (j, (i, c)), true) => if c then (μ j i).2 else (μ j i).1
  | a => ε a

theorem real_law (ε : Pr J P0 × Bool → Bool) (μ : J → Mk) :
    (σm h0 h1).φ ε * (∏ j, κ β j ε (μ j)) * 2 ^ (Fintype.card J * 24) =
      ∏ p : Pr J P0, φ2 β (sub ε μ (p, false)) (sub ε μ (p, true)) := by
  simp only [σm, Ad.SrcB.law, Ad.SrcB.blk, Equiv.refl_symm, Equiv.refl_apply, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, Fintype.prod_bool, sub, κ, if_true,
    Bool.false_eq_true, if_false]
  rw [mul_right_comm _ _ (∏ j, _), mul_right_comm]
  congr 1
  rw [mul_comm (Fintype.card J), pow_mul, ← card_univ, ← prod_const, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [show (2 : ℝ) ^ 24 = ∏ _i : Fin 12, (4 : ℝ) by simp; norm_num, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [φ2_eq h0 h1, φ2_eq h0 h1]; ring

variable {Ω : Type} [Fintype Ω] (L : Law Ω) (ρ : ℝ) (U : Matrix (Pr J P0 × Bool) (Pr J P0 × Bool) ℝ)

noncomputable def Sr : Source (((Pr J P0 × Bool → Bool) × (Pr J P0 × Bool → Ω)) × (J → Mk))
    (Pr J P0 × Bool) where
  w ξ := (srcS1 L ρ U (σm h0 h1)).w ξ.1 * ∏ j, κ β j ξ.1.1 (ξ.2 j)
  x ξ := L.x ρ U (sub ξ.1.1 ξ.2) ξ.1.2
  w_nonneg ξ := mul_nonneg ((srcS1 L ρ U (σm h0 h1)).w_nonneg _) (prod_nonneg fun j _ =>
    prod_nonneg fun i _ => mul_nonneg (k1_nonneg h0 h1 _ _) (k1_nonneg h0 h1 _ _))
  sum_w := by
    rw [Fintype.sum_prod_type, ← (srcS1 L ρ U (σm h0 h1)).sum_w]
    refine sum_congr rfl fun ξ _ => ?_
    dsimp only
    rw [← mul_sum, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun j m => κ β j ξ.1 m]
    simp [κ_sum h0 h1]

noncomputable def split (Y : Layout (Pr J P0 × Bool) J)
    (hY : ∀ j m, (Sum.inl m, true) ∉ Y.I j) :
    Split Y (Sr h0 h1 L ρ U) (srcS1 L ρ U (σm h0 h1)) Mk where
  e := Equiv.refl _
  κ j ξ m := κ β j ξ.1 m
  κ_nonneg j ξ m := prod_nonneg fun i _ => mul_nonneg (k1_nonneg h0 h1 _ _) (k1_nonneg h0 h1 _ _)
  κ_sum j ξ := κ_sum h0 h1 j ξ.1
  w_eq _ := rfl
  x_eq ξ j a ha := by
    have : sub ξ.1.1 ξ.2 a = ξ.1.1 a := by
      rcases a with ⟨m | p, _ | _⟩
      · rfl
      · exact absurd ha (hY j m)
      · rfl
      · rfl
    simp only [Sr, srcS1, Law.x, Graupel.Rejection.Abstract.flip, sign, Pi.smul_apply, Equiv.refl_apply, this]

theorem σm_bounds :
    (∀ ε, |(σm (J := J) (P0 := P0) h0 h1).φ ε - 1| ≤ (1 + 3 * β) ^ Fintype.card (Pr J P0) - 1) ∧
    average (fun ε => ((σm (J := J) (P0 := P0) h0 h1).φ ε - 1) ^ 2) ≤
      (1 + 3 * β ^ 2) ^ Fintype.card (Pr J P0) - 1 := by
  constructor
  · intro ε
    have hd := Ad.SrcB.prod_dev (s := (univ : Finset (Pr J P0))) (lo := 1 - β) (hi := 1 + 3 * β)
      (a := fun p => Sum.elim (fun _ => φ1 β (ε (p, false))) (fun _ => φ2 β (ε (p, false)) (ε (p, true))) p)
      (by linarith) (by linarith) (by linarith) fun p _ => by
        cases p <;> simp only [Sum.elim_inl, Sum.elim_inr, φ1, φ2] <;> split <;> constructor <;> linarith
    rw [card_univ] at hd
    refine le_trans hd (max_le le_rfl ?_)
    have b1 := one_add_mul_le_pow (a := -β) (by linarith) (Fintype.card (Pr J P0))
    have b2 := one_add_mul_le_pow (a := 3 * β) (by linarith) (Fintype.card (Pr J P0))
    have b3 : 0 ≤ (Fintype.card (Pr J P0) : ℝ) * β := by positivity
    rw [← sub_eq_add_neg] at b1
    linarith
  · unfold σm
    rw [Ad.SrcB.avg_sq, ← card_univ, ← prod_const]
    refine sub_le_sub_right (prod_le_prod₀ (fun p _ => ?_) fun p _ => ?_) _
    · unfold average; positivity
    · unfold average
      rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
      cases p <;> simp [Fintype.sum_prod_type, φ1, φ2, Equiv.boolArrowEquivProd] <;>
        nlinarith [sq_nonneg β]

omit h0 h1 in
theorem σm_shipped : Fintype.card (Pr (Fin 7) (Fin 10072) × Bool) = 20480 ∧
    (∀ ε, |(σm (J := Fin 7) (P0 := Fin 10072) (β := 1 / 769 ^ 3) (by positivity) (by norm_num)).φ ε - 1| ≤
      1 / 14000) ∧
    average (fun ε => ((σm (J := Fin 7) (P0 := Fin 10072) (β := 1 / 769 ^ 3) (by positivity)
      (by norm_num)).φ ε - 1) ^ 2) ≤ 1 / 2 ^ 41 := by
  have hc : Fintype.card (Pr (Fin 7) (Fin 10072)) = 10240 := by simp
  obtain ⟨s1, s2⟩ := σm_bounds (J := Fin 7) (P0 := Fin 10072) (β := 1 / 769 ^ 3) (by positivity)
    (by norm_num)
  have a1 := Ad.SrcVS.one_add_pow_le' (x := 3 * (1 / 769 ^ 3 : ℝ)) (n := 10240) (by positivity)
    (by norm_num)
  have a2 := Ad.SrcVS.one_add_pow_le' (x := 3 * (1 / 769 ^ 3 : ℝ) ^ 2) (n := 10240) (by positivity)
    (by norm_num)
  rw [hc] at s1 s2
  generalize (1 + 3 * (1 / 769 ^ 3 : ℝ)) ^ 10240 = X at a1 s1
  generalize (1 + 3 * (1 / 769 ^ 3 : ℝ) ^ 2) ^ 10240 = Z at a2 s2
  refine ⟨by simp, fun ε => (s1 ε).trans ?_, s2.trans ?_⟩
  · clear s1 s2; norm_num at a1 ⊢; linarith
  · clear s1 s2; norm_num at a2 ⊢; linarith

end Mldsa.LawG.VG.Mask
