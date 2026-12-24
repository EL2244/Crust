import Glaze.Game.Proof.Argument.Trees
import Glaze.Game.Quantum.At228.Proof.Argument.Plan
import Glaze.Game.Quantum.At228.Proof.Argument.Places
import Glaze.Game.Quantum.At228.Statement.Complete
import Common.Threshold.Proof.Fixed
import Glaze.Game.Proof.Argument.Honest
/-! # Values and steps of an honest proof -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (noDraw_climb noDraw_grow poly_eval through_degree)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Honest
export Glaze.Game.Argument.Honest (poly_coeffs poly_degree through_sum)
end Glaze.Game.At228.Argument.Honest
noncomputable section
namespace Glaze.Game.At228.Argument.Honest
open Common hiding Vec
open Common.Hop Common.Threshold Polynomial Function Classical Matrix
open Finset hiding image
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans)

/-- The gaps of an honest proof vanish. -/
def HonestGaps : Prop := ∀ (Γ : Setting) (t : Start Γ) κ col (γ : Mix) j, Fair κ col →
  Solves Γ.ρ t.2.1 (fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) →
  let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
  gaps t col γ j (coeffs 183 (maskOne X P j + γ.rules rows /ₘ vanish)) (coeffs 59 (maskTwo X P j + spread (γ.laws Γ.ρ t.2.1) basis rows).divX) = 0

attribute [local irreducible] HashTree.grow HashTree.climb each NoDraw pointAt work

theorem noDraw_ora (z : Ora₃ Γ) : NoDraw (ora₃ z) := noDraw_call z
@[simp] theorem eval_ora (z : Ora₃ Γ) : eval g (ora₃ z) = g z := rfl
theorem noDraw_node (l r : Dig) : NoDraw (ora₃ (Γ := Γ) (.node l r)) := noDraw_ora _
theorem noDraw_tree (l r : Dig) : NoDraw (ora₃ (Γ := Γ) (.tree l r)) := noDraw_ora _
theorem noDraw_front (b : Name Γ) (l t) : NoDraw (front b l t) := by
  unfold front
  exact noDraw_bind (noDraw_grow noDraw_node _ _) fun _ => noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ =>
    noDraw_pure _
theorem noDraw_commit (x : Sealed) (b : Name Γ) : NoDraw (x.commit b) := by
  unfold Sealed.commit
  exact noDraw_bind (noDraw_each fun _ => noDraw_ora _) fun _ => noDraw_front _ _ _
theorem noDraw_work (t : Start Γ) (q v) : ∀ k n, NoDraw (work t q v k n)
  | 0, _ => by rw [work]; exact noDraw_pure _
  | k + 1, _ => by
    rw [work]; exact noDraw_bind (noDraw_ora _) fun _ => by split_ifs; exacts [noDraw_pure _, noDraw_work t q v k _]
theorem noDraw_check (π : Proof) (b : Name Γ) (s d x) : NoDraw (π.check b s d x) := by
  unfold Proof.check
  refine noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ =>
    noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun w => noDraw_bind (noDraw_each fun p => ?_) fun _ => noDraw_pure _
  cases (if p ∈ w.2 then π.shown p else none) with
  | none => exact noDraw_pure _
  | some y => exact noDraw_bind (noDraw_ora _) fun _ => noDraw_climb noDraw_node _ _ _ _
theorem noDraw_opening (o : Opening) (r : Root Γ) (B s) : NoDraw (o.check r B s) := by
  unfold Opening.check
  exact noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_climb noDraw_tree _ _ _ _) fun _ =>
    noDraw_bind (noDraw_climb noDraw_tree _ _ _ _) fun _ => noDraw_bind (noDraw_check _ _ _ _ _) fun _ => noDraw_pure _

theorem work_done (t : Start Γ) (q v) : ∀ k n, (eval g (work t q v k n)).2 ≠ ∅ →
    g (.finish t q v (eval g (work t q v k n)).1) = (0, (eval g (work t q v k n)).2)
  | 0, _, h => (h (by rw [work]; rfl)).elim
  | k + 1, n, h => by
    have e : eval g (work t q v (k + 1) n) = if (g (.finish t q v n)).1 = 0 then (n, (g (.finish t q v n)).2)
        else eval g (work t q v k (n + 1)) := by
      rw [work, eval_bind, eval_ora]; split_ifs <;> rfl
    by_cases c : (g (.finish t q v n)).1 = 0
    · rw [e, if_pos c]; exact Prod.ext c rfl
    · rw [e, if_neg c] at h ⊢; exact work_done t q v k _ h

/-- The sent combinations of an honest block are the combinations of its rows. -/
theorem combined (x : Sealed) (h : ∀ c : Fin 236, 236 ≤ c.val → x.col c = 0) (e : Fin 7 → Score) (i k) :
    rowOf k (Values.col (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r) i)
      (fun u => ∑ r, e i ^ r.val * x.more u k r) = ∑ r, e i ^ r.val • x.row k r := by
  unfold Sealed.row rowOf
  rw [← through_sum (fun r : Fin 23 => e i ^ r.val)]
  refine congrArg through (funext fun t => ?_)
  split_ifs
  · unfold Values.col
    split_ifs with c
    · exact poly_eval ..
    · simp only [h _ (not_lt.1 c), Pi.zero_apply, mul_zero, sum_const_zero]
  · rfl

theorem leafValues_rows (γ t) {e : Fin 7 → Score} (v : Values) (p) (inj : Injective e) (ne : ∀ i, e i ≠ 0) (a : Rows)
    (h : ∀ i k, (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) = ∑ r, e i ^ r.val * a k r) :
    (leafValues γ t e v p fun k r => a k (r.castLE (by norm_num))).1 = a := by
  funext k r
  by_cases c : r.val < 16
  · exact dif_pos c
  have rhs : (fun i => (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r : Fin 16, e i ^ r.val * a k (r.castLE (by norm_num))) =
      (Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val)) *ᵥ fun j => a k ⟨16 + j, by omega⟩ := by
    funext i
    rw [h, sum_rows]
    simp [mulVec, dotProduct]
  refine (dif_neg c).trans ((congrFun (congrArg _ rhs) _).trans ?_)
  rw [mulVec_mulVec, nonsing_inv_mul _ (tall_unit inj ne), one_mulVec]
  congr 1
  ext
  have := r.2
  simp only [Fin.val_ofNat]; omega
theorem leafValues_masks (γ t e v p top j) :
    (leafValues γ t e v p top).2 j = (poly (t j)).eval (pointAt p) - ∑ k, ∑ r, γ j k r * (leafValues γ t e v p top).1 k r := rfl
theorem row_degree (x : Sealed) (k r) : (x.row k r).degree ≤ (90 : ℕ) := through_degree (n := 90) (by norm_num) _

theorem leafValues_true (x : Sealed) (h : ∀ c : Fin 236, 236 ≤ c.val → x.col c = 0) (γ : Fin 22 → Rows) {e : Fin 7 → Score}
    (inj : Injective e) (ne : ∀ i, e i ≠ 0) (p) :
    leafValues γ (fun j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)) e
      (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r) p
      (fun k r => (x.row k (r.castLE (by norm_num))).eval (pointAt p)) =
    (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p)) := by
  have rows := leafValues_rows γ (fun j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))
    (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r) p inj ne
    (fun k r => (x.row k r).eval (pointAt p)) fun i k => by
      rw [combined x h e i k]; simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  refine Prod.ext rows (funext fun j => ?_)
  have d : (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r).degree ≤ (90 : ℕ) :=
    (degree_add_le ..).trans (max_le (poly_degree _) ((degree_sum_le ..).trans (Finset.sup_le fun k _ =>
      (degree_sum_le ..).trans (Finset.sup_le fun r _ => (degree_smul_le ..).trans (row_degree x k r)))))
  rw [leafValues_masks, rows, poly_coeffs d]
  simp only [eval_add, eval_finset_sum, eval_smul, smul_eq_mul, add_sub_cancel_right]

theorem points_range {t : Start Γ} {q} {e} (h : e ∈ (Ora₃.points t q).law.support) : Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val := by
  refine given_passes (test := fun e : Fin 7 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val) (fun z => ?_) h
  have val (i : Fin 7) : ((2 ^ 20 + i.val : ℕ) : Score).val = 2 ^ 20 + i.val := ZMod.val_cast_of_lt (by simp only [prime]; omega)
  refine (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z |>.notMem_of_mem_left
    (PMF.mem_support_uniformOfFintype fun i => ((2 ^ 20 + i.val : ℕ) : Score)) ⟨fun a b e => Fin.ext ?_, fun i => by rw [val]; omega⟩
  have := congrArg ZMod.val e
  simp only [val] at this; omega
theorem points_ok {t : Start Γ} {q} {e} (h : e ∈ (Ora₃.points t q).law.support) : Injective e ∧ ∀ i, e i ≠ 0 := by
  have := points_range h
  refine ⟨this.1, fun i z => ?_⟩
  have := this.2 i
  rw [z, ZMod.val_zero] at this; omega

end Glaze.Game.At228.Argument.Honest
