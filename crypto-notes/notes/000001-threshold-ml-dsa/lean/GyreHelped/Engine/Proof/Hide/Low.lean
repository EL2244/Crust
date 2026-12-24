import GyreHelped.Engine.Proof.Hide.LanesInv
import GyreHelped.Engine.Proof.Shares.Points
/-! # Low moves

A *low* move is a polynomial of degree at most `D₀` that is zero at the `h` helpers `C'`. Low moves are closed under the linear
maps of the check, and a low move with zero lanes is zero, since it has `D₀ + 1` roots. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
variable (g : Geometry) (C' : Finset (Fin g.M))

/-- Sixteen low moves. -/
def LowE (P : Ext Fq[X]) : Prop := ∀ k, LowMove g C' (P k)

variable {g C'}
theorem lowMove_zero : LowMove g C' 0 := ⟨by simp, fun _ _ => by simp⟩
theorem LowMove.add {P Q : Fq[X]} (hP : LowMove g C' P) (hQ : LowMove g C' Q) : LowMove g C' (P + Q) :=
  ⟨(natDegree_add_le _ _).trans (max_le hP.1 hQ.1), fun j hj => by rw [eval_add, hP.2 j hj, hQ.2 j hj, add_zero]⟩
theorem LowMove.smul {P : Fq[X]} (c : Fq) (hP : LowMove g C' P) : LowMove g C' (c • P) :=
  ⟨(natDegree_smul_le _ _).trans hP.1, fun j hj => by rw [eval_smul, hP.2 j hj, smul_zero]⟩
theorem LowMove.neg {P : Fq[X]} (hP : LowMove g C' P) : LowMove g C' (-P) :=
  ⟨by rw [natDegree_neg]; exact hP.1, fun j hj => by rw [eval_neg, hP.2 j hj, neg_zero]⟩
theorem LowMove.sub {P Q : Fq[X]} (hP : LowMove g C' P) (hQ : LowMove g C' Q) : LowMove g C' (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg
theorem lowMove_sum {ι : Type} (t : Finset ι) (P : ι → Fq[X]) (h : ∀ i ∈ t, LowMove g C' (P i)) :
    LowMove g C' (∑ i ∈ t, P i) := by
  induction t using Finset.induction_on with
  | empty => simpa using lowMove_zero
  | insert a t ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem lowE_zero : LowE g C' 0 := fun _ => lowMove_zero
theorem LowE.add {P Q : Ext Fq[X]} (hP : LowE g C' P) (hQ : LowE g C' Q) : LowE g C' (P + Q) := fun k => (hP k).add (hQ k)
theorem LowE.sub {P Q : Ext Fq[X]} (hP : LowE g C' P) (hQ : LowE g C' Q) : LowE g C' (P - Q) := fun k => (hP k).sub (hQ k)
theorem LowE.neg {P : Ext Fq[X]} (hP : LowE g C' P) : LowE g C' (-P) := fun k => (hP k).neg
theorem lowE_sum {ι : Type} (t : Finset ι) (P : ι → Ext Fq[X]) (h : ∀ i ∈ t, LowE g C' (P i)) : LowE g C' (∑ i ∈ t, P i) :=
  fun k => by rw [Finset.sum_apply]; exact lowMove_sum t _ fun i hi => h i hi k
theorem LowE.act {P : Ext Fq[X]} (r : Ext Fq) (hP : LowE g C' P) : LowE g C' (r.act P) := fun k =>
  lowMove_sum univ _ fun i _ => (hP _).smul _
theorem lowE_scale {P : Fq[X]} (r : Ext Fq) (hP : LowMove g C' P) : LowE g C' (r.scale P) := fun k => hP.smul _
theorem lowE_of {P : Fq[X]} (hP : LowMove g C' P) : LowE g C' (Ext.of P) := fun k => by
  unfold Ext.of; split_ifs
  · exact hP
  · exact lowMove_zero
theorem lowE_interp (lo n : ℕ) (v : ℕ → Ext Fq[X]) (r : Ext Fq) (h : ∀ j, LowE g C' (v j)) :
    LowE g C' (interp lo n v r) := lowE_sum _ _ fun j _ => (h j).act _
theorem lowE_chunk (K len : ℕ) (w : ℕ → Ext Fq[X]) (mask : Ext Fq[X]) (c p : ℕ) (hw : ∀ i, LowE g C' (w i))
    (hm : LowE g C' mask) : LowE g C' (chunk K len w mask c p) := by
  unfold chunk; split_ifs
  · exact hm
  · exact hw _
  · exact lowE_zero
theorem lowE_atF (K lo len : ℕ) (w : ℕ → Ext Fq[X]) (mask : Ext Fq[X]) (x : Ext Fq) (p : ℕ) (hw : ∀ i, LowE g C' (w i))
    (hm : LowE g C' mask) : LowE g C' (atF K lo len w mask x p) :=
  lowE_interp _ _ _ _ fun c => lowE_chunk K len w mask c p hw hm

/-- A low move with zero lanes is zero. -/
theorem lowMove_eq_zero (hg : g.Ok) (hC' : #C' = g.h) {P : Fq[X]} (h : LowMove g C' P)
    (hl : ∀ s : Fin g.κ, P.eval (lanePt s) = 0) : P = 0 := by
  have hsmall := hg.small
  let f : C' ⊕ Fin g.κ → Fq := Sum.elim (fun c => helperPt c.1) lanePt
  have hf : Injective f := by
    rintro (⟨a, ha⟩ | s) (⟨b, hb⟩ | t) e
    · simp only [f, Sum.elim_inl] at e
      exact congrArg Sum.inl (Subtype.ext (helperPt_injective (by have := hg.1; omega) e))
    · exact absurd e (helperPt_ne_lanePt hsmall a t)
    · exact absurd e.symm (helperPt_ne_lanePt hsmall b s)
    · exact congrArg Sum.inr (lanePt_injective (by omega) e)
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf ?_ ?_
  · rintro (⟨a, ha⟩ | s)
    · exact h.2 a ha
    · exact hl s
  · rw [Fintype.card_sum, Fintype.card_coe, hC', Fintype.card_fin]
    have := h.1; have := hg.1; unfold Geometry.D₀ at *; omega

/-- Sixteen values of polynomials at a point. -/
def evalE (x : Fq) (P : Ext Fq[X]) : Ext Fq := fun k => (P k).eval x
@[simp] theorem evalE_add (x : Fq) (P Q : Ext Fq[X]) : evalE x (P + Q) = evalE x P + evalE x Q := by
  funext k; simp [evalE]
@[simp] theorem evalE_sub (x : Fq) (P Q : Ext Fq[X]) : evalE x (P - Q) = evalE x P - evalE x Q := by
  funext k; simp [evalE]
@[simp] theorem evalE_neg (x : Fq) (P : Ext Fq[X]) : evalE x (-P) = -evalE x P := by funext k; simp [evalE]
@[simp] theorem evalE_zero (x : Fq) : evalE x 0 = 0 := by funext k; simp [evalE]
theorem evalE_sum (x : Fq) {ι : Type} (t : Finset ι) (P : ι → Ext Fq[X]) :
    evalE x (∑ i ∈ t, P i) = ∑ i ∈ t, evalE x (P i) := by
  funext k; simp [evalE, Finset.sum_apply, eval_finset_sum]
theorem evalE_act (x : Fq) (r : Ext Fq) (P : Ext Fq[X]) : evalE x (r.act P) = r.act (evalE x P) := by
  funext k; simp only [evalE, Ext.act, eval_finset_sum, eval_smul, smul_eq_mul]
theorem evalE_scale (x : Fq) (r : Ext Fq) (P : Fq[X]) : evalE x (r.scale P) = r.scale (P.eval x) := by
  funext k; simp [evalE, Ext.scale, smul_eq_mul]
theorem evalE_of (x : Fq) (P : Fq[X]) : evalE x (Ext.of P) = Ext.of (P.eval x) := by
  funext k; simp only [evalE, Ext.of]; split_ifs <;> simp
theorem evalE_interp (x : Fq) (lo n : ℕ) (v : ℕ → Ext Fq[X]) (r : Ext Fq) :
    evalE x (interp lo n v r) = interp lo n (fun c => evalE x (v c)) r := by
  simp [interp, evalE_sum, evalE_act]
theorem evalE_chunk (x : Fq) (K len : ℕ) (w : ℕ → Ext Fq[X]) (mask : Ext Fq[X]) (c p : ℕ) :
    evalE x (chunk K len w mask c p) = chunk K len (fun i => evalE x (w i)) (evalE x mask) c p := by
  unfold chunk; split_ifs <;> simp
theorem evalE_atF (x : Fq) (K lo len : ℕ) (w : ℕ → Ext Fq[X]) (mask : Ext Fq[X]) (r : Ext Fq) (p : ℕ) :
    evalE x (atF K lo len w mask r p) = atF K lo len (fun i => evalE x (w i)) (evalE x mask) r p := by
  simp only [atF, evalE_interp, evalE_chunk]
end Hide
end GyreHelped.Engine
