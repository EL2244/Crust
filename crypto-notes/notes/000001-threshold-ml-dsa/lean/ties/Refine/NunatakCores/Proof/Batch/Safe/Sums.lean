import Refine.NunatakCores.Proof.Batch.Safe.Sums.Ties
/-! # The difference, the ties, the cells and the tags over K -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {sh : key.Share} {y : State}

theorem before_sure (h : Mid sh y) (e : y.x.done + 1 = sumsAt y.x.plan y.layout → y.joint = [] ∧ Masked y ∧ Lowered y) :
    Sure (beforeSum sh sh.group.profile (matrix sh.group) y) fun y' => Then sh y y' ∧ y'.mask = y.mask ∧ y'.difference = y.difference ∧
      (y.x.done + 1 ≠ sumsAt y.x.plan y.layout → y' = y) ∧ (y.x.done + 1 = sumsAt y.x.plan y.layout → Jointed sh.group.profile y' ∧
        (sh.group.profile.form = .Exact → y'.shared.length = y'.core.length)) := by
  unfold beforeSum
  split_ifs with c f
  · exact .pure ⟨.refl h, rfl, rfl, fun _ => rfl, fun t => absurd t c⟩
  all_goals
    have d := not_not.1 c
    obtain ⟨j, m, l⟩ := e d
  · have t := h.1.lays.difference.1.2.2.2.2.2
    rw [if_neg (by rw [f]; simp)] at t
    refine Sure.bind (Sure.lift (round_sure h (by unfold sumsAt at d; omega))) fun y1 ⟨t1, e1⟩ => ?_
    rw [e1] at t1 ⊢
    refine Sure.lift ((coarse_sure t1.1 d j m l _).mono fun y2 ⟨t2, a, b, g⟩ => ⟨t1.trans t2, a, b, fun n => absurd d n, fun _ => ⟨?_, fun n => ?_⟩⟩)
    · rw [Jointed, g, (h.1.lays.row.coarse f).2.2 1]; rfl
    · cases f.symm.trans n
  · exact (exact_sure h d (by cases g : sh.group.profile.form <;> simp_all) j m l _).mono fun y1 ⟨t, a, b, g, s⟩ =>
      ⟨t, a, b, fun n => absurd d n, fun _ => ⟨g, fun _ => s⟩⟩
theorem after_sure (h : Mid sh y) (e : sh.group.profile.form = .Exact → y.x.done = sumsAt y.x.plan y.layout → y.shared.length = y.core.length) :
    Fine (afterSum sh.group.profile (matrix sh.group) y) fun y' => Then sh y y' ∧ y'.mask = y.mask ∧ y'.low = y.low ∧ y'.joint = y.joint ∧
      y'.core = y.core ∧ (y.x.done ≠ sumsAt y.x.plan y.layout → y'.shared = y.shared) ∧
      (y.x.done ≠ knownAt y.x.plan y.layout → y'.difference = y.difference) ∧ (y.x.done = knownAt y.x.plan y.layout → Celled y') := by
  unfold afterSum
  refine Fine.bind (Q := fun y1 => Then sh y y1 ∧ y1 = { y with x := y1.x, shared := y1.shared } ∧
    (y.x.done ≠ sumsAt y.x.plan y.layout → y1.shared = y.shared)) ?_ fun y1 ⟨t1, e1, s1⟩ => ?_
  · split_ifs with c
    · exact (sides_sure h c.1 c.2 (e c.1 c.2)).mono fun y1 ⟨t, u⟩ => ⟨t, by rw [u], fun n => absurd c.2 n⟩
    · exact .pure ⟨.refl h, rfl, fun _ => rfl⟩
  refine Fine.bind (Q := fun y2 => Then sh y1 y2 ∧ y2 = { y1 with x := y2.x }) ?_ fun y2 ⟨t2, e2⟩ => ?_
  · split_ifs with c
    · exact factors_sure t1.1 (by rw [t1.2.1.2.2.1, t1.2.1.2.2.2.2.2.1]; exact c.2) _
    · exact .pure ⟨.refl t1.1, rfl⟩
  have t := t1.trans t2
  split_ifs with c
  · have c2 : y2.x.done = knownAt y2.x.plan y2.layout := by rw [t.2.1.2.1, t.2.1.2.2.1, t.2.1.2.2.2.2.2.1]; exact c
    refine (round_sure t.1 (c2 ▸ le_max_left ..)).bind fun y3 ⟨t3, e3⟩ => (cells_sure t3.1 (by rw [e3]; exact c2) _).mono fun y4 ⟨t4, e4, k⟩ => ?_
    refine ⟨(t.trans t3).trans t4, ?_, ?_, ?_, ?_, fun n => ?_, fun n => absurd c n, fun _ => k⟩
    iterate 4 rw [e4, e3, e2, e1]
    rw [e4, e3, e2]; exact s1 n
  · refine .pure ⟨t, ?_, ?_, ?_, ?_, fun n => ?_, fun _ => ?_, fun n => absurd n c⟩
    iterate 4 rw [e2, e1]
    · rw [e2]; exact s1 n
    · rw [e2, e1]
theorem lastly_sure (h : Mid sh y) (e : y.x.done + 1 = tagsAt y.x.plan y.layout → Celled y) :
    Fine (lastly sh sh.group.profile y) fun y' => Then sh y y' ∧ y' = { y with x := y'.x } := by
  unfold lastly
  split_ifs with c
  · exact .pure ⟨.refl h, rfl⟩
  have d := not_not.1 c
  have L := h.1.lays
  have F := h.1.flow
  have t := h.next (form_next h.2)
  have one : 1 ≤ y.x.done := by
    have := (h.2.plain.steps _ L.difference.1.1).2.2.2.1
    have := F.late
    have := le_max_right (openedAt y.x.plan y.layout) (sumsAt y.x.plan y.layout)
    unfold knownAt sumsAt at *; omega
  refine .need h.2.ready ?_
  unfold bitTags
  refine (mapM_fine (fun _ => True) fun s ms => (mapM_fine (fun _ => True) fun w mw => ?_).mono fun _ _ => trivial).bind fun W _ => ?_
  · have hs := List.mem_range.1 ms
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 mw
    obtain ⟨⟨a, b, -⟩, r⟩ := (L.upper hs).w.2 v mv
    have m := List.mem_append_left (((slot y.layout s).nonces.toList ++ (slot y.layout s).blocks.toList).flatMap (·.kept.val)) mv
    exact .need ⟨a, form_all h.2 one F.early (fun w hw u mu => let ⟨M, mM, mj⟩ := F.shown w hw u mu; (e d).2 M mM u mj) F.source
      (L.own.1 _ (slot_held L hs) v m) (F.kept _ (slot_held L hs) v m) a.2.1 b (by omega)⟩ (.pure trivial)
  · refine (each_fine (fun _ x => Next y.x x) (form_next h.2) fun v hv x n => ?_).bind fun x n => .pure ⟨h.next n, rfl⟩
    split_ifs
    swap
    · exact .pure n
    have lt : v < y.layout.tags.val.length := L.tags.1 ▸ hv
    obtain ⟨⟨a, k, r, cn, -, ro⟩, -⟩ := (L.tags.2 v lt).2
    refine (hand_fine n.1 ?_).mono fun _ => n.trans
    rw [Party.MayHand, n.2.1.1, bang lt]
    exact ⟨a, r, cn, n.1.until (by rw [n.2.1.2.2.2.1, ro]; omega), by rw [k]; trivial⟩

end Refine.NunatakCores.Prep.Sound
