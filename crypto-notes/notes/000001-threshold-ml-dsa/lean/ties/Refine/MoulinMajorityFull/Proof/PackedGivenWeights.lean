import Refine.MoulinMajorityFull.Proof.PackedShapeCalls
import Refine.MoulinMajorityFull.Proof.PointsSpecMixAll
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Rust.MoulinMajorityFull.Funs.PackedGiven
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable {K : Type} [_root_.Field K]

def prodOver (n a : ℕ) (h : ℕ → K) : K := (((List.range n).filter (· ≠ a)).map h).prod
theorem prodOver_succ (n a : ℕ) (h : ℕ → K) : prodOver (n + 1) a h = prodOver n a h * if n = a then 1 else h n := by
  unfold prodOver
  rw [List.range_succ, List.filter_append]
  by_cases e : n = a
  · subst e; simp
  · simp [e]

variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem below_loop_spec (L : Laws I m) (points : Slice F) (hp : Goods L points.val) (a : Usize)
    (ha : a.val < points.val.length) (acc : F) (hacc : L.good acc) :
    packed.given.denominators_loop0_loop0 I ⟨0#usize, Slice.len points⟩ points a acc ⦃ r => L.good r ∧
      L.val r = L.val acc * prodOver points.val.length a.val (fun b =>
        (points.val.map L.val).getD a.val 0 - (points.val.map L.val).getD b 0) ⦄ := by
  unfold packed.given.denominators_loop0_loop0
  refine Turns.span_loop _ (fun p (r : F) => L.good r ∧ L.val r = L.val acc * prodOver p a.val (fun b =>
    (points.val.map L.val).getD a.val 0 - (points.val.map L.val).getD b 0)) _ _ _ _ (by simp)
    ⟨hacc, by simp [prodOver]⟩ ?_ ?_
  · intro b it it' r hb en ⟨I1, I2⟩
    have hbl : b.val < points.val.length := by simpa using hb
    by_cases e : b = a
    · subst e
      simp [packed.given.denominators_loop0_loop0.body, en, I1, I2, prodOver_succ, List.getD_eq_getElem?_getD]
    · have e' : b.val ≠ a.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [packed.given.denominators_loop0_loop0.body, en]
      rw [if_neg e']
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have gx : L.good x := hp x (by rw [hx]; exact List.getElem_mem _)
      have gy : L.good y := hp y (by rw [hy]; exact List.getElem_mem _)
      step with L.sub x y gx gy as ⟨d, gd, ed⟩
      step with L.mul r d I1 gd as ⟨r', gr, er⟩
      refine ⟨_, rfl, gr, ?_⟩
      rw [er, I2, ed, hx, hy, prodOver_succ, if_neg e', mul_assoc]
      simp [List.getD_eq_getElem?_getD, ha, hbl]
  · intro it it' r en I
    simp only [packed.given.denominators_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

omit [X : Rust.Ext] in
theorem above_loop_spec (L : Laws I m) (points : Slice F) (hp : Goods L points.val) (a : Usize) (x : F) (hx : L.good x)
    (acc : F) (hacc : L.good acc) :
    packed.given.weight_loop I ⟨0#usize, Slice.len points⟩ points a x acc ⦃ r => L.good r ∧
      L.val r = L.val acc * prodOver points.val.length a.val (fun b => L.val x - (points.val.map L.val).getD b 0) ⦄ := by
  unfold packed.given.weight_loop
  refine Turns.span_loop _ (fun p (r : F) => L.good r ∧ L.val r = L.val acc * prodOver p a.val (fun b =>
    L.val x - (points.val.map L.val).getD b 0)) _ _ _ _ (by simp) ⟨hacc, by simp [prodOver]⟩ ?_ ?_
  · intro b it it' r hb en ⟨I1, I2⟩
    have hbl : b.val < points.val.length := by simpa using hb
    by_cases e : b = a
    · subst e
      simp [packed.given.weight_loop.body, en, I1, I2, prodOver_succ, List.getD_eq_getElem?_getD]
    · have e' : b.val ≠ a.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [packed.given.weight_loop.body, en]
      rw [if_neg e']
      step as ⟨y, hy⟩
      have gy : L.good y := hp y (by rw [hy]; exact List.getElem_mem _)
      step with L.sub x y hx gy as ⟨d, gd, ed⟩
      step with L.mul r d I1 gd as ⟨r', gr, er⟩
      refine ⟨_, rfl, gr, ?_⟩
      rw [er, I2, ed, hy, prodOver_succ, if_neg e', mul_assoc]
      simp [List.getD_eq_getElem?_getD, hbl]
  · intro it it' r en I
    simp only [packed.given.weight_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

omit [X : Rust.Ext] in
theorem weight_code_spec (L : Laws I m) (points below : Slice F) (hp : Goods L points.val) (hb : Goods L below.val)
    (a : Usize) (ha : a.val < below.val.length) (x : F) (hx : L.good x) :
    packed.given.weight I points below a x ⦃ r => L.good r ∧ L.val r = L.val (below.val[a.val]'ha) *
      prodOver points.val.length a.val (fun b => L.val x - (points.val.map L.val).getD b 0) ⦄ := by
  unfold packed.given.weight
  step as ⟨y, hy⟩
  have gy : L.good y := hb y (by rw [hy]; exact List.getElem_mem _)
  step with above_loop_spec L points hp a x hx y gy as ⟨r, gr, er⟩
  exact ⟨gr, by rw [er, hy]⟩

omit [X : Rust.Ext] in
theorem denominators_code_spec (L : Laws I m) (points : Slice F) (hp : Goods L points.val) :
    packed.given.denominators I points ⦃ r => Goods L r.val ∧ r.val.map L.val =
      (List.range points.val.length).map fun a => (prodOver points.val.length a (fun b =>
        (points.val.map L.val).getD a 0 - (points.val.map L.val).getD b 0))⁻¹ ⦄ := by
  unfold packed.given.denominators packed.given.denominators_loop0
  obtain ⟨one, eo, go, vo⟩ := spec_imp_exists L.one
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => r.val.length = p ∧ Goods L r.val ∧ r.val.map L.val =
    (List.range p).map fun a => (prodOver points.val.length a (fun b =>
        (points.val.map L.val).getD a 0 - (points.val.map L.val).getD b 0))⁻¹) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [Goods, alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro a it it' r ha en ⟨I0, I1, I2⟩
    have hal : a.val < points.val.length := by simpa using ha
    simp only [packed.given.denominators_loop0.body, en, bind_tc_ok, eo]
    step with below_loop_spec L points hp a hal one go as ⟨b, gb, eb⟩
    step with L.inv b gb as ⟨v, gv, ev⟩
    have hrl : r.val.length < Usize.max := by rw [I0]; scalar_tac
    step as ⟨r', er'⟩
    refine ⟨_, rfl, by simp [er', I0], ?_, ?_⟩
    · intro z hz; rw [er', List.mem_append] at hz
      rcases hz with hz | hz
      · exact I1 z hz
      · simp at hz; exact hz ▸ gv
    · rw [er', List.map_append, I2, List.range_succ, List.map_append]
      simp [ev, eb, vo]
  · intro it it' r en I
    simp only [packed.given.denominators_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.2.1, ?_⟩
    simpa using I.2.2
end Refine.MoulinMajorityFull.Packed
