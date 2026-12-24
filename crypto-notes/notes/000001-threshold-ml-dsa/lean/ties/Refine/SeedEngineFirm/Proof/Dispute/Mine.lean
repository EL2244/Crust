import Refine.SeedEngineFirm.Proof.Dispute.Sums
import Refine.SeedEngineFirm.Proof.Dispute.Others
/-! # What a preparer has -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- What a preparer has for one test. -/
structure Mine (C : Dead R T) (I : field.Whole T) (u : sums.View) (v : View R) (a : answer.Own T) (o : Own R) : Prop extends OnTest C I u v where
  stored : Stored u.store v.toSeen
  kept : Kept v
  own : IsOwn C a v o

theorem size_le {P : Plan} (L : Laws C P I) (w : Prop) : C.size w ≤ 1312 := by
  obtain ⟨-, a, -, c, -, -, -, -, d⟩ := L.shape
  unfold Dead.size
  split
  · simpa using ringBytes_le d.ok 1
  · exact (Nat.mul_le_mul a c).trans (by norm_num)
theorem put_all_spec {P : Plan} (L : Laws C P I) {x : Slice T} {y} (h : C.Are x.val y) (hl : y.length < 2 ^ 40) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 56) : answer.put_all I x out ⦃ r => bytes r.val = bytes out.val ++ y.flatMap (C.put True) ∧
      r.val.length = out.val.length + y.length * C.size True ⦄ := by
  have sz := size_le L True
  obtain ⟨g, rfl⟩ := h
  rw [List.length_map] at hl ⊢
  unfold answer.put_all answer.put_all_loop
  refine Batch.Proof.list_loop x.val _ (fun p (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ (p.map C.el).flatMap (C.put True) ∧
    r.val.length = out.val.length + p.length * C.size True) _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩ -
    simp only [answer.put_all_loop.body, e, bind_tc_ok]
    step as ⟨t, et⟩
    have : (x.val.take i.val).length * C.size True ≤ 2 ^ 40 * 1312 := Nat.mul_le_mul (by simp; omega) sz
    refine spec_bind (L.put t r (g _ (et ▸ List.getElem_mem _)) (by omega)) fun r' ⟨e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [e1, g1, et, List.map_append, List.flatMap_append, List.append_assoc]; simp
    · rw [← bytes_length, e1, List.length_append, e2, bytes_length, g2, List.length_append, Nat.add_mul]; simp [Nat.add_assoc]
  · rintro it it' r e g
    simp only [answer.put_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem points_spec (h : On C I u b) (hs : Stored u.store b) (hc : IsCache cache b) {ring} (hr : classOf ring = C.cls) (r : rows.Reads) {l}
    (hl : r.lanes.val.map (fun a => (a.1.val, a.2.val)) = l)
    (ok : ∀ a ∈ l, a.1 < b.P.nodes.val.length ∧ (node b.P a.1).ring = ring ∧ a.2 < (node b.P a.1).count.val) :
    answer.points I u cache r ⦃ x => List.Forall₂ (IsValue C (IsWhole ring)) x.val (l.map fun a => point C b a.1 a.2) ⦄ := by
  subst hl
  unfold answer.points answer.points_loop
  refine Batch.Proof.list_loop r.lanes.val _ (fun p (x : alloc.vec.Vec (sums.Value T)) => List.Forall₂ (IsValue C (IsWhole ring)) x.val
    (p.map fun a => point C b a.1.val a.2.val)) _ _ _ (by simp) .nil ?_ ?_
  · rintro i it it' x hi e g -
    simp only [answer.points_loop.body, e, bind_tc_ok]
    obtain ⟨q1, q2, q3⟩ := ok _ (List.mem_map_of_mem (List.getElem_mem hi))
    refine spec_bind (vec_get _ i hi) ?_
    rintro ⟨w, j⟩ e1
    refine spec_bind (vec_get _ i hi) ?_
    rintro _ rfl
    rw [← e1] at q1 q2 q3 ⊢
    refine spec_bind (point_spec h hs hc w j q1 q3 (q2 ▸ hr)) fun y ey => ?_
    have : x.val.length < Usize.max := by
      have := g.length_eq
      have : r.lanes.val.length ≤ Usize.max := by scalar_tac
      simp only [List.length_map, List.length_take] at *; omega
    step as ⟨x', ex⟩
    exact ⟨_, rfl, by rw [ex, List.map_append]; exact List.rel_append g (.cons (q2 ▸ ey) .nil)⟩
  · rintro it it' x e g
    simp only [answer.points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.map_map]⟩

end Refine.SeedEngineFirm.Dispute
