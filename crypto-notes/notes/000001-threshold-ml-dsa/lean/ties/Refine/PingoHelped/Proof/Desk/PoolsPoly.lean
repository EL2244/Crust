import Refine.PingoHelped.Proof.Desk.Base
import Refine.Glaze.Proof.Rotation.Loops
import Mathlib.LinearAlgebra.Lagrange
/-! # The coefficients of the toss -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session After)
open List (range finRange ofFn)
open Polynomial glaze_helped.coordinator
open Refine.Glaze.Rotation (Falling nextDown next_down)

/-- v holds the n values g. -/
def Has (v : List field.Fe) (n : ℕ) (g : ℕ → F) : Prop := v.length = n ∧ ∀ i (h : i < v.length), Is v[i] (g i)
theorem Has.mono {v n g g'} (h : Has v n g) (e : ∀ i < n, g i = g' i) : Has v n g' := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Has.set {v n g} (h : Has v n g) (i : ℕ) {x y} (hx : Is x y) : Has (v.set i x) n (Function.update g i y) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]
  split
  · rename_i e; subst e; rwa [Function.update_self]
  · rename_i e; rw [Function.update_of_ne (Ne.symm e)]; exact h.2 j _
theorem Has.put {v : alloc.vec.Vec field.Fe} {n g} (h : Has v.val n g) (i : Usize) {x y} (hx : Is x y) :
    Has (v.set i x).val n (Function.update g i.val y) := by rw [alloc.vec.Vec.set_val_eq]; exact h.set _ hx
theorem Has.zeros {v : List field.Fe} {n} (h : v = List.replicate n field.Fe.ZERO) : Has v n 0 :=
  ⟨by simp [h], fun i _ => by simp only [h, List.getElem_replicate]; exact zero_is⟩

theorem shift_loop (n l : Usize) (hn : 1 ≤ n.val) (hl : l.val < 2 ^ 32) (v : alloc.vec.Vec field.Fe) (g) (h : Has v.val n.val g) :
    coefficients_loop0_loop0_loop0 ⟨⟨1#usize, n⟩⟩ v l ⦃ r => Has r.val n.val fun i => if 1 ≤ i then g (i - 1) - g i * (l.val + 1) else g i ⦄ := by
  unfold coefficients_loop0_loop0_loop0
  refine loop.spec_decr_nat (fun x => x.1.iter.end.val) (fun x => x.1.iter.start.val = 1 ∧ 1 ≤ x.1.iter.end.val ∧ x.1.iter.end.val ≤ n.val ∧
    Has x.2.val n.val fun i => if x.1.iter.end.val ≤ i then g (i - 1) - g i * (l.val + 1) else g i) _ _ _ ?_
    ⟨rfl, hn, le_rfl, h.mono fun i hi => (if_neg (by simpa using hi)).symm⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, c', c⟩ := spec_imp_exists (next_down it)
  have ls := h4.1
  simp only [coefficients_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  split at c
  · obtain ⟨rfl, c⟩ := c
    dsimp only
    step as ⟨i1, e1⟩
    step as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    have a := h4.2 i1.val (by omega); have b := h4.2 it'.iter.end.val (by omega)
    beta_reduce at a b
    rw [← hf, if_neg (by omega)] at a; rw [← hf1, if_neg (by omega)] at b
    simp only [lift, bind_tc_ok]
    have k : (UScalar.cast .U64 l).val = l.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i3, e3⟩
    step as ⟨f2, h5⟩
    step as ⟨f3, h6⟩
    step with sub_spec f f3 a.1 h6.1 as ⟨f4, h7⟩
    step as ⟨w, back, _, hb⟩
    refine ⟨by rw [c', h1], by omega, by omega, ?_, by omega⟩
    rw [hb]
    refine (h4.put _ h7).mono fun i _ => ?_
    by_cases q : i = it'.iter.end.val
    · subst q
      rw [Function.update_self, if_pos le_rfl, a.2, h6.2, b.2, h5.2, e3, k, e1]; simp
    · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · subst c
    refine (spec_ok _).2 ?_
    rwa [show it.iter.end.val = 1 by omega] at h4

theorem basis_loop (n j : Usize) (hj : j.val < n.val) (hn : n.val < 2 ^ 32) (v : alloc.vec.Vec field.Fe) (h : Has v.val n.val (1 : F[X]).coeff) :
    coefficients_loop0_loop0 ⟨0#usize, n⟩ n j v field.Fe.ONE ⦃ b d =>
      Has b.val n.val (∏ l ∈ (Finset.range n.val).erase j.val, (X - C (l + 1 : F))).coeff ∧
      Is d (∏ l ∈ (Finset.range n.val).erase j.val, ((j.val + 1 : F) - (l + 1))) ⦄ := by
  unfold coefficients_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec field.Fe × field.Fe) =>
    Has s.1.val n.val (∏ l ∈ (Finset.range k).erase j.val, (X - C (l + 1 : F))).coeff ∧
      Is s.2 (∏ l ∈ (Finset.range k).erase j.val, ((j.val + 1 : F) - (l + 1)))) _ _ _ _ (by simp) ⟨by simpa using h, by simpa using one_is⟩ ?_ ?_
  · rintro l it it' ⟨b, d⟩ hl e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [coefficients_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : l.val ≠ j.val := by scalar_tac
      have ins : (Finset.range (l.val + 1)).erase j.val = insert l.val ((Finset.range l.val).erase j.val) := by
        rw [Finset.range_add_one, Finset.erase_insert_of_ne ne]
      have fresh : l.val ∉ (Finset.range l.val).erase j.val := by simp
      simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
      step with shift_loop n l (by omega) (by omega) b _ h1 as ⟨b1, g1⟩
      have := g1.1
      step as ⟨f, hf⟩
      have a := g1.2 0 (by omega)
      beta_reduce at a
      rw [← hf, if_neg (by omega)] at a
      simp only [lift, bind_tc_ok]
      have k : (UScalar.cast .U64 l).val = l.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨i1, e1⟩
      step as ⟨f1, h5⟩
      step as ⟨f2, h6⟩
      step with neg_spec f2 h6.1 as ⟨f3, h7⟩
      step as ⟨w, back, _, hb⟩
      have c1 : (UScalar.hcast .I128 j).val = j.val := by simp; exact Int.bmod_eq_of_le (by omega) (by omega)
      have c2 : (UScalar.hcast .I128 l).val = l.val := by simp; exact Int.bmod_eq_of_le (by omega) (by omega)
      step as ⟨i4, e4⟩
      step as ⟨f4, h8⟩
      step as ⟨d1, h9⟩
      refine ⟨_, rfl, ?_, h9.1, ?_⟩
      · rw [hb, ins, Finset.prod_insert fresh, mul_comm]
        refine (g1.put _ h7).mono fun i _ => ?_
        rcases i with _ | i
        · rw [show (0#usize).val = 0 from rfl, Function.update_self, mul_coeff_zero, h6.2, h5.2, e1, k, a.2]; simp; ring
        · rw [Function.update_of_ne (by simp), if_pos (by omega), coeff_mul_X_sub_C]; rfl
      · rw [h9.2, h8.2, h2.2, e4, c1, c2, ins, Finset.prod_insert fresh]; push_cast; ring
    · have q : l.val = j.val := by scalar_tac
      have same : (Finset.range (l.val + 1)).erase j.val = (Finset.range l.val).erase j.val := by
        rw [Finset.range_add_one, q, Finset.erase_insert_eq_erase]
      exact (spec_ok _).2 ⟨_, rfl, same ▸ h1, same ▸ h2⟩
  · rintro it it' ⟨b, d⟩ e h
    simp only [coefficients_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem add_loop (n : Usize) (o b : alloc.vec.Vec field.Fe) (w) {g p y} (ho : Has o.val n.val g) (hb : Has b.val n.val p) (hw : Is w y) :
    coefficients_loop0_loop1 ⟨0#usize, n⟩ o b w ⦃ r => Has r.val n.val fun i => g i + y * p i ⦄ := by
  unfold coefficients_loop0_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec field.Fe) => Has s.val n.val fun i => if i < k then g i + y * p i else g i) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · intro i it it' s hi e h
    have := h.1; have := hb.1
    simp only [coefficients_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    have a := h.2 i.val (by omega); have c := hb.2 i.val (by omega)
    beta_reduce at a
    rw [← hf, if_neg (by omega)] at a; rw [← hf1] at c
    step as ⟨f2, h2⟩
    step with add_spec f f2 a.1 h2.1 as ⟨f3, h3⟩
    step as ⟨_, back, _, e'⟩
    refine ⟨_, rfl, ?_⟩
    rw [e']
    refine (h.put _ h3).mono fun k _ => ?_
    by_cases q : k = i.val
    · subst q; rw [Function.update_self, if_pos (by omega), a.2, h2.2, hw.2, c.2]
    · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · intro it it' s e h
    simp only [coefficients_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h.mono fun i hi => if_pos hi⟩

theorem coefficients_spec (x : Slice field.Fe) (y : ℕ → F) (hn : x.length < 2 ^ 32) (h : Has x.val x.length y) : coefficients x ⦃ r =>
    Has r.val x.length (Lagrange.interpolate (Finset.range x.length) (fun i => (i + 1 : F)) y).coeff ⦄ := by
  unfold coefficients coefficients_loop0
  have n : x.len.val = x.length := by simp
  step with alloc.vec.from_elem_spec field.Fe.Insts.CoreCloneClone field.Fe.ZERO x.len rfl as ⟨o, ho, _⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec field.Fe) => Has s.val x.length
    (∑ j ∈ Finset.range k, C (y j) * Lagrange.basis (Finset.range x.length) (fun i => (i + 1 : F)) j).coeff) _ _ _ _ (by simp)
    ((Has.zeros (n ▸ ho)).mono fun _ _ => by simp) ?_ ?_
  · intro j it it' s hj e hs
    simp only [coefficients_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with alloc.vec.from_elem_spec field.Fe.Insts.CoreCloneClone field.Fe.ZERO x.len rfl as ⟨b, hb, lb⟩
    step as ⟨_, back, _, e'⟩
    have one : Has (back field.Fe.ONE).val x.len.val (1 : F[X]).coeff := by
      rw [e']
      refine ((Has.zeros hb).put _ one_is).mono fun i _ => ?_
      rcases i with _ | i <;> simp [coeff_one]
    step with basis_loop x.len j hj (by omega) _ one as ⟨b2, d, g1, g2⟩
    step as ⟨f, hf⟩
    step as ⟨f1, h1⟩
    step as ⟨w, hw⟩
    step with add_loop x.len s b2 w (n ▸ hs) g1 hw as ⟨r, hr⟩
    refine ⟨_, rfl, (n ▸ hr).mono fun i _ => ?_⟩
    have a := h.2 j.val (by simpa using hj)
    rw [Finset.sum_range_succ, coeff_add, h1.2, g2.2, hf, a.2, Lagrange.basis, n]
    simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, coeff_C_mul, mul_assoc]
  · intro it it' s e hs
    simp only [coefficients_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [Lagrange.interpolate_apply, ← n]⟩

end Refine.PingoHelped
