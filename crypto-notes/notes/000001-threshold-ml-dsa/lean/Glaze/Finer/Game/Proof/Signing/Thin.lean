import Glaze.Finer.Game.Proof.Signing.Plan
import Glaze.Finer.Game.Proof.Signing.ThinCert
import Glaze.Finer.Game.Proof.Signing.ThinMean
-- A copy of `Glaze.Game.Proof.Signing.Thin` for cells of 11 bits and more signers.
/-! # Under most matrices the dual sum stays small when few places are left out -/
noncomputable section
namespace Glaze.Game.Signing
open Real Finset Common Common.Smoothing MoulinMajority.Live.Hints.Cert
open scoped ENNReal Matrix

namespace Dropped
theorem zero_row {u : ℝ} (hu : 0 < u) (h : u ≤ 20000000000) {n : ℕ} (D : Fin n → Finset (Fin 256)) (v : Fin n → Rq) :
    ∏ k, ∏ i ∈ D k, th u (v k i) ≤ (Wq : ℝ) ^ n := by
  refine (prod_le_prod₀ (fun k _ => prod_nonneg fun _ _ => th_nonneg _ _) (g := fun _ => (Wq : ℝ)) fun k _ => ?_).trans_eq
    (by rw [prod_const, card_univ, Fintype.card_fin])
  simpa only [pow_one] using prod_le_cap (m := 1) (th_nonneg u) (th_le_th_zero hu) (one_le_th_zero hu) (th_pow_le' hu h le_rfl) (v k)
    (one_mul_card (D k))

theorem Wq_pow : (Wq : ℝ) ^ 5 * Wq ^ 6 ≤ 1 + 1 / 2 ^ 18 := by
  have := (Rat.cast_le (K := ℝ)).2 (show Wq ^ 5 * Wq ^ 6 ≤ 1 + 1 / 2 ^ 18 by decide +kernel)
  push_cast at this
  exact this

theorem sum_split {V : Type} [Fintype V] [DecidableEq V] [Zero V] (g : V → ℝ) {x y : ℝ} (h0 : g 0 ≤ x) (h : ∑ v ∈ univ.erase 0, g v ≤ y) :
    ∑ v, g v ≤ x + y := by
  rw [← add_sum_erase _ _ (mem_univ 0)]
  exact add_le_add h0 h
end Dropped
open Dropped

theorem thinMostly : ThinMostly := by
  obtain ⟨b1, b2, H1, H2, hb⟩ := bounds
  obtain ⟨E, E0, hE, cover⟩ := majorant (th_nonneg _) (th_nonneg _) H1 H2
  have u1 : dualVar (115000 ^ 2) ≤ (134.6 : ℚ) := dualVar_le (by norm_num) (by norm_num) (by norm_num)
  have u2 : dualVar (240 ^ 2) ≤ (30885200 : ℚ) := dualVar_le (by norm_num) (by norm_num) (by norm_num)
  refine (markov_unif E E0 Thin (a := 1 / 2 ^ 25) (b := 3 / 2 ^ 18) (by norm_num) (fun A hA P hP => ?_)
    ((hE.trans hb).trans_eq (by norm_num))).trans_eq (by rw [ofReal_half_pow, one_div, ENNReal.inv_pow])
  obtain ⟨p1, p2, p3⟩ := hP
  let D1 (l : Fin 5) : Finset (Fin 256) := {i | .inl (l, i) ∈ P}
  let D2 (k : Fin 6) : Finset (Fin 256) := {i | .inr (k, i) ∈ P}
  have c1 : ∑ l, #(D1 l) ≤ 1 := by convert card_rows_le p1
  have c2 : ∑ k, #(D2 k) ≤ 100 := by convert card_rows_le p2
  let G (v : Fin 6 → Rq) : ℝ := (∏ l, ∏ i ∈ (D1 l)ᶜ, th (134.6 : ℚ) (colMap v (fun k => A k l) i)) * ∏ k, ∏ i ∈ (D2 k)ᶜ, th (30885200 : ℚ) (v k i)
  have total : ∑ v, G v ≤ 1 + 1 / 2 ^ 18 + 3 / 2 ^ 18 := by
    refine sum_split G (le_trans ?_ Wq_pow) ((cover A D1 D2 c1 (fun l => le_trans ?_ c1) c2 p3).trans hA)
    · exact mul_le_mul (zero_row (by norm_num) (by norm_num) _ fun l => colMap 0 fun k => A k l) (zero_row (by norm_num) (by norm_num) _ 0)
        (prod_nonneg fun _ _ => prod_nonneg fun _ _ => th_nonneg _ _) (by unfold Wq; positivity)
    · exact single_le_sum (f := fun l => #(D1 l)) (fun _ _ => Nat.zero_le _) (mem_univ l)
  rw [← sum_curry (α := Fin 6) (β := Fin 256) (γ := Fq) G] at total
  refine (sub_le_sub_right ((sum_le_sum fun a _ => ?_).trans total) 1).trans_eq (by norm_num)
  rw [prod_split P]
  simp only [barA_inl, barA_inr, blocks, Sum.elim_inl, Sum.elim_inr]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => prod_nonneg fun _ _ => th_nonneg _ _)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => th_nonneg _ _) <;>
    refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => th_nonneg _ _) fun _ _ => prod_le_prod₀ (fun _ _ => th_nonneg _ _) fun _ _ => ?_
  exacts [th_mono (dualVar_pos (by norm_num)) u1 _, th_mono (dualVar_pos (by norm_num)) u2 _]

end Glaze.Game.Signing
