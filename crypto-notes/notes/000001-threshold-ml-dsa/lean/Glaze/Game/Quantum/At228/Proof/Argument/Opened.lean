import Glaze.Game.Quantum.At228.Proof.Argument.Said
import Glaze.Game.Proof.Argument.Masks
import Glaze.Game.Proof.Argument.Opened
/-! # The combined values and the opened entries are uniform, and the verifier's formulas give the rest of a leaf -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Top degree_lt_iff_le_pred mean_onto_part node_inj poly_degree_lt poly_eval poly_of_coeffs through_add through_degree through_self through_sum two_lists)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
open scoped ENNReal

/-- Seven combinations and the first 16 of 23 values fix all values. -/
theorem tall_ext {F : Type} [Field F] {e : Fin 7 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0) {a a' : Fin 23 → F}
    (low : ∀ r : Fin 16, a (r.castLE (by norm_num)) = a' (r.castLE (by norm_num))) (h : ∀ i, ∑ r, e i ^ r.val * a r = ∑ r, e i ^ r.val * a' r) :
    a = a' := by
  have high : (fun j : Fin 7 => a ⟨16 + j, by omega⟩) = fun j : Fin 7 => a' ⟨16 + j, by omega⟩ :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (tall_unit inj ne)) (funext fun i => by
      have := h i
      rw [sum_rows, sum_rows] at this
      simp only [low] at this
      exact add_left_cancel this)
  funext r
  by_cases c : r.val < 16
  · exact low ⟨r, c⟩
  · have := congrFun high ⟨r - 16, by omega⟩
    have e : (⟨16 + (r.val - 16), by omega⟩ : Fin 23) = r := Fin.ext (by simp only; omega)
    simpa only [e] using this
theorem split_more {F : Type} [Field F] [Fintype F] {e : Fin 7 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0) :
    Bijective fun more : Fin 32 → Fin 4 → Fin 23 → F => ((fun i k u => ∑ r, e i ^ r.val * more u k r : Fin 7 → Fin 4 → Fin 32 → F),
      (fun u k r => more u k (r.castLE (by norm_num)) : Fin 32 → Fin 4 → Fin 16 → F)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a a' h => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    funext u k
    exact tall_ext inj ne (fun r => congrFun (congrFun (congrFun h₂ u) k) r) fun i => congrFun (congrFun (congrFun h₁ i) k) u
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]

theorem rowOf_add (k col col' more more') : rowOf k (col + col') (more + more') = rowOf k col more + rowOf k col' more' := by
  unfold rowOf
  rw [← through_add]
  refine congrArg through (funext fun t => ?_)
  simp only [Pi.add_apply]
  split_ifs <;> rfl
theorem rowOf_sum {ι : Type} (s : Finset ι) (c : ι → Score) (k) (col : ι → Fin 236 → Score) (more : ι → Fin 32 → Score) :
    rowOf k (fun g => ∑ i ∈ s, c i * col i g) (fun u => ∑ i ∈ s, c i * more i u) = ∑ i ∈ s, c i • rowOf k (col i) (more i) := by
  unfold rowOf
  rw [← through_sum]
  refine congrArg through (funext fun t => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl
theorem rowOf_degree (k col more) : (rowOf k col more).degree ≤ 90 := through_degree (n := 90) (by norm_num) _
/-- The further values of a row reach any values at 32 positions. -/
theorem reach_places (k : Fin 4) {G : Finset (Fin 8192)} (hG : #G ≤ 32) (t : Fin 8192 → Score) :
    ∃ m, ∀ p ∈ G, (rowOf k 0 m).eval (pointAt p) = t p := by
  obtain ⟨f, d, low, high⟩ := two_lists univ G ((node_inj 59 (by norm_num)).sumElim coset.1 fun a p => (coset.2 p a (by omega)).symm) 0 t
  replace d : f.degree < (91 : ℕ) := d.trans_le (by rw [card_univ, Fintype.card_fin]; exact_mod_cast (by omega))
  refine ⟨fun u => f.eval ((59 + u.val + 1 : ℕ) : Score), fun p hp => ?_⟩
  have : rowOf k 0 (fun u => f.eval ((59 + u.val + 1 : ℕ) : Score)) = f := by
    refine Eq.trans (congrArg through (funext fun u => ?_)) (through_self (by norm_num) d)
    split_ifs with c
    · exact (low ⟨u, c⟩ (mem_univ _)).symm
    · have : 59 + (Fin.ofNat 32 (u.val - 59)).val = u := by simp only [Fin.val_ofNat]; omega
      simp only [this]
  rw [this, high p hp]
/-- The opened entries for the columns `col` and the further values `m` of the first 16 rows. -/
def topsOf (col : Fin 236 → Fin 23 → Score) (m : Fin 32 → Top) (p : Fin 8192) : Top :=
  fun k r => (rowOf k (col · (r.castLE (by norm_num))) (m · k r)).eval (pointAt p)
theorem topsOf_add (col col' m m') : topsOf (col + col') (m + m') = topsOf col m + topsOf col' m' := by
  funext p k r
  simp only [Pi.add_apply, topsOf, ← eval_add, ← rowOf_add]
  rfl
theorem mean_tops (col) {G : Finset (Fin 8192)} (hG : #G ≤ 32) (φ : (Fin 8192 → Top) → ℝ≥0∞) (hφ : ∀ a a', (∀ p ∈ G, a p = a' p) → φ a = φ a') :
    mean (Common.unif (Fin 32 → Top)) (fun m => φ (topsOf col m)) = mean (Common.unif (Fin 8192 → Top)) φ := by
  let L : (Fin 32 → Top) →+ Fin 8192 → Top := AddMonoidHom.mk' (topsOf 0) fun a b => by rw [← topsOf_add, add_zero]
  rw [← mean_onto_part G L (fun t => ?_) (topsOf col 0) φ hφ]
  · exact mean_congr _ fun m _ => congrArg φ (by rw [AddMonoidHom.mk'_apply, ← topsOf_add, add_zero, zero_add])
  · choose m hm using fun k r => reach_places k hG fun p => t p k r
    exact ⟨fun u k r => m k r u, fun p hp => funext fun k => funext fun r => by
      rw [AddMonoidHom.mk'_apply, ← hm k r p hp, topsOf]; rfl⟩

/-- The masks that the test leaves. -/
def remask (z : Sealed) (γ : Fin 22 → Rows) (t : Test) : Sealed := { z with mask := fun j => coeffs 91 (poly (t j) - ∑ k, ∑ r, γ j k r • z.row k r) }
theorem rows_degree (z : Sealed) (c : Rows) : (∑ k, ∑ r, c k r • z.row k r).degree < (91 : ℕ) :=
  degree_lt_iff_le_pred.2 ((degree_sum_le ..).trans (Finset.sup_le fun _ _ => (degree_sum_le ..).trans (Finset.sup_le fun _ _ =>
    (degree_smul_le ..).trans (rowOf_degree ..))))
/-- The verifier's values of an opened leaf are the true ones. -/
theorem leafValues_true (z : Sealed) (last : ∀ g, 236 ≤ g.val → z.col g = 0) (γ t) {e : Fin 7 → Score} (inj : Injective e) (ne : ∀ i, e i ≠ 0) (p) :
    leafValues γ t e (fun i g => (poly (z.col (g.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * z.more u k r) p
      (fun k r => (z.row k (r.castLE (by norm_num))).eval (pointAt p)) =
    (fun k r => (z.row k r).eval (pointAt p), fun j => (poly ((remask z γ t).mask j)).eval (pointAt p)) := by
  set v : Values := (fun i g => (poly (z.col (g.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * z.more u k r)
  set top : Top := fun k r => (z.row k (r.castLE (by norm_num))).eval (pointAt p)
  have rows : (leafValues γ t e v p top).1 = fun k r => (z.row k r).eval (pointAt p) := funext fun k =>
    tall_ext inj ne (fun r => dif_pos r.2) fun i => by
      have : v.col i = fun g => ∑ r : Fin 23, e i ^ r.val * z.col g r := funext fun g => by
        unfold Values.col
        split_ifs with c
        · exact poly_eval ..
        · simp only [last g (by omega), Pi.zero_apply, mul_zero, sum_const_zero]
      rw [leafValues_meet _ _ _ _ _ inj ne, this, rowOf_sum univ (fun r : Fin 23 => e i ^ r.val) k (fun r g => z.col g r) fun r u => z.more u k r]
      simp only [eval_finset_sum, eval_smul, smul_eq_mul, Sealed.row]
  refine Prod.ext rows (funext fun j => ?_)
  have : (leafValues γ t e v p top).2 j = (poly (t j)).eval (pointAt p) - ∑ k, ∑ r, γ j k r * (leafValues γ t e v p top).1 k r := rfl
  rw [this, rows]
  simp only [remask]
  rw [poly_of_coeffs ((degree_sub_le ..).trans_lt (max_lt (poly_degree_lt _) (rows_degree ..)))]
  simp only [eval_sub, eval_finset_sum, eval_smul, smul_eq_mul]

end Glaze.Game.At228.Argument
