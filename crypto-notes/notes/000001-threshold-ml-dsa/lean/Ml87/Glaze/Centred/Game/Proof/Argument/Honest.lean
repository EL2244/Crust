import Ml87.Glaze.Centred.Game.Proof.Argument.Trees
import Ml87.Glaze.Centred.Game.Proof.Argument.Places
import Ml87.Glaze.Centred.Game.Statement.Complete
import Common.Threshold.Proof.Fixed
-- A copy of `Glaze.Centred.Game.Proof.Argument.Honest` at the constants of ML-DSA-87.
/-! # Values and steps of an honest proof -/
noncomputable section
namespace Glaze.Game.Argument.Honest
open Common hiding Vec
open Common.Hop Common.Threshold Polynomial Function Classical Matrix
open Finset hiding image
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans)

/-- The gaps of an honest proof vanish. -/
def HonestGaps : Prop := ∀ (Γ : Setting) (t : Start Γ) κ col (γ : Mix) j, Fair κ col →
  Solves (Γ.row (Shown.size t.2.1)) t.2.1 (fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) →
  let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
  gaps t col γ j (coeffs 174 (maskOne X P j + γ.rules rows /ₘ vanish)) (coeffs 57 (maskTwo X P j + spread (γ.laws (Γ.row (Shown.size t.2.1)) t.2.1) basis rows).divX) = 0

attribute [local irreducible] HashTree.grow HashTree.climb each NoDraw pointAt work

theorem noDraw_ora (z : Ora₃ Γ) : NoDraw (ora₃ z) := noDraw_call z
@[simp] theorem eval_ora (z : Ora₃ Γ) : eval g (ora₃ z) = g z := rfl
theorem noDraw_node (l r : Seed) : NoDraw (ora₃ (Γ := Γ) (.node l r)) := noDraw_ora _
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

theorem poly_coeffs {n : ℕ} {p : Score[X]} (h : p.degree ≤ n) : poly (coeffs (n + 1) p) = p := by
  refine (Fin.sum_univ_eq_sum_range (fun r => monomial r (p.coeff r)) (n + 1)).trans ?_
  exact (as_sum_range' p _ (Nat.lt_succ_of_le (natDegree_le_of_degree_le h))).symm
theorem poly_degree {n : ℕ} (a : Fin (n + 1) → Score) : (poly a).degree ≤ n :=
  (degree_sum_le ..).trans (Finset.sup_le fun r _ => (degree_monomial_le ..).trans (by exact_mod_cast Nat.le_of_lt_succ r.2))

theorem through_sum {n m : ℕ} (c : Fin m → Score) (a : Fin m → Fin n → Score) :
    through (fun t => ∑ r, c r * a r t) = ∑ r, c r • through (a r) := by
  simp only [through, ← map_smul, ← map_sum]
  congr 1
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The sent combinations of an honest block are the combinations of its rows. -/
theorem combined (x : Sealed) (h : ∀ c : Fin 224, 221 ≤ c.val → x.col c = 0) (e : Fin 6 → Score) (i k) :
    rowOf k (Values.col (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r) i)
      (fun u => ∑ r, e i ^ r.val * x.more u k r) = ∑ r, e i ^ r.val • x.row k r := by
  unfold Sealed.row rowOf
  rw [← through_sum (fun r : Fin 22 => e i ^ r.val)]
  refine congrArg through (funext fun t => ?_)
  split_ifs
  · unfold Values.col
    split_ifs with c
    · exact poly_eval ..
    · simp only [h _ (not_lt.1 c), Pi.zero_apply, mul_zero, sum_const_zero]
  · rfl

theorem leafValues_rows (γ t) {e : Fin 6 → Score} (v : Values) (p) (inj : Injective e) (ne : ∀ i, e i ≠ 0) (a : Rows)
    (h : ∀ i k, (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) = ∑ r, e i ^ r.val * a k r) :
    (leafValues γ t e v p fun k r => a k (r.castLE (by norm_num))).1 = a := by
  funext k r
  by_cases c : r.val < 16
  · exact dif_pos c
  have rhs : (fun i => (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r : Fin 16, e i ^ r.val * a k (r.castLE (by norm_num))) =
      (Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val)) *ᵥ fun j => a k ⟨16 + j, by omega⟩ := by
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
theorem row_degree (x : Sealed) (k r) : (x.row k r).degree ≤ (82 : ℕ) := through_degree (n := 82) (by norm_num) _

theorem leafValues_true (x : Sealed) (h : ∀ c : Fin 224, 221 ≤ c.val → x.col c = 0) (γ : Fin 20 → Rows) {e : Fin 6 → Score}
    (inj : Injective e) (ne : ∀ i, e i ≠ 0) (p) :
    leafValues γ (fun j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)) e
      (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r) p
      (fun k r => (x.row k (r.castLE (by norm_num))).eval (pointAt p)) =
    (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p)) := by
  have rows := leafValues_rows γ (fun j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))
    (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r) p inj ne
    (fun k r => (x.row k r).eval (pointAt p)) fun i k => by
      rw [combined x h e i k]; simp only [eval_finset_sum, eval_smul, smul_eq_mul]
  refine Prod.ext rows (funext fun j => ?_)
  have d : (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r).degree ≤ (82 : ℕ) :=
    (degree_add_le ..).trans (max_le (poly_degree _) ((degree_sum_le ..).trans (Finset.sup_le fun k _ =>
      (degree_sum_le ..).trans (Finset.sup_le fun r _ => (degree_smul_le ..).trans (row_degree x k r)))))
  rw [leafValues_masks, rows, poly_coeffs d]
  simp only [eval_add, eval_finset_sum, eval_smul, smul_eq_mul, add_sub_cancel_right]

theorem points_range {t : Start Γ} {q} {e} (h : e ∈ (Ora₃.points t q).law.support) : Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val := by
  refine given_passes (test := fun e : Fin 6 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val) (fun z => ?_) h
  have val (i : Fin 6) : ((2 ^ 20 + i.val : ℕ) : Score).val = 2 ^ 20 + i.val := ZMod.val_cast_of_lt (by simp only [prime]; omega)
  refine (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z |>.notMem_of_mem_left
    (PMF.mem_support_uniformOfFintype fun i => ((2 ^ 20 + i.val : ℕ) : Score)) ⟨fun a b e => Fin.ext ?_, fun i => by rw [val]; omega⟩
  have := congrArg ZMod.val e
  simp only [val] at this; omega
theorem points_ok {t : Start Γ} {q} {e} (h : e ∈ (Ora₃.points t q).law.support) : Injective e ∧ ∀ i, e i ≠ 0 := by
  have := points_range h
  refine ⟨this.1, fun i z => ?_⟩
  have := this.2 i
  rw [z, ZMod.val_zero] at this; omega

section Steps
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {b : β}
theorem mem_after {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (m : b ∈ (fixed g (p >>= f)).support) :
    b ∈ (fixed g (f (eval g p))).support := by rwa [Witness.fixed_bind, fixed_eval g h, PMF.pure_bind] at m
theorem mem_bind {p : Prog Z V α} {f : α → Prog Z V β} (m : b ∈ (fixed g (p >>= f)).support) :
    ∃ a ∈ (fixed g p).support, b ∈ (fixed g (f a)).support := by rwa [Witness.fixed_bind, PMF.mem_support_bind_iff] at m
theorem mem_pure {a : β} (m : b ∈ (fixed g (pure a : Prog Z V β)).support) : b = a := (PMF.mem_support_pure_iff ..).1 m
theorem mem_sample {p : PMF β} (m : b ∈ (fixed g (sample p : Prog Z V β)).support) : b ∈ p.support := by
  rwa [show fixed g (sample p : Prog Z V β) = p from PMF.bind_pure p] at m
theorem mem_each : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}, a ∈ (fixed g (each n f)).support → ∀ i, a i ∈ (fixed g (f i)).support
  | 0, _, _, _, i => i.elim0
  | n + 1, f, a, m, i => by
    rw [each] at m
    obtain ⟨x, hx, m⟩ := mem_bind m
    obtain ⟨y, hy, m⟩ := mem_bind m
    obtain rfl := mem_pure m
    exact Fin.cases hx (fun j => mem_each hy j) i
end Steps

end Glaze.Game.Argument.Honest
