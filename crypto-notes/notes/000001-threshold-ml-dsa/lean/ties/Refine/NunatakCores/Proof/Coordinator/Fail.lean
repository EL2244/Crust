import Refine.NunatakCores.Proof.Coordinator.Close
import Refine.NunatakCores.Proof.Coordinator.Messages
/-! # Failed batches, and the call for salts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

def freedBy (l : List Known) (f : Option Live) : List Known :=
  f.elim l fun f => l.map fun h => if h.state = .bound f.of.key then { h with state := .free } else h
def closingBy (l : List Ident) (f : Option Live) : List Ident := f.elim l fun f => l ++ [f.of.key]
theorem closeIf_eq (b : Board) (f : Option Live) :
    b.closeIf f = { b with items := freedBy b.items f, closing := closingBy b.closing f } := by cases f <;> rfl
theorem freedBy_length (l : List Known) (f : Option Live) : (freedBy l f).length = l.length := by cases f <;> simp [freedBy]
theorem drops_eq (xs : List Ident) (b : Board) : xs.foldl Board.drop b =
    { b with items := (xs.foldl (fun s x => taken s.1 s.2 x) (b.items, b.dropped)).1,
             dropped := (xs.foldl (fun s x => taken s.1 s.2 x) (b.items, b.dropped)).2 } := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, drop_eq]
theorem takens (xs : List Ident) (s : List Known × List Ident) : let r := xs.foldl (fun s x => taken s.1 s.2 x) s
    r.1.length + r.2.length = s.1.length + s.2.length ∧ s.2.length ≤ r.2.length ∧ ∀ h ∈ r.1, h ∈ s.1 := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a, b, c⟩ := ih (taken s.1 s.2 x)
    have := taken_length s.1 s.2 x
    exact ⟨by simp only [List.foldl_cons]; omega, by simp only [List.foldl_cons]; omega, fun h m => taken_mem (c h m)⟩
theorem batch_eq (x : coordinator.Ready) (g : Array U8 64#usize) : (due x).key.1 = bytes g.val ↔ x.batch = g :=
  ⟨fun e => Aeneas.Std.Array.ext _ _ (bytes_injective e), fun e => by rw [← e]; rfl⟩

theorem close_of_spec (c : Coordinator) (o : Option coordinator.Live) (g : Array U8 64#usize) (hc : FitCoordinator c)
    (h : c.closing.val.length < Usize.max) :
    Coordinator.close_of c o g ⦃ r c' => r.map live = (o.map live).filter (·.of.key.1 ≠ bytes g.val) ∧ (∀ x ∈ r, x ∈ o) ∧
      Becomes c c' ((board c).closeIf ((o.map live).filter (·.of.key.1 = bytes g.val))) ∧
      c'.closing.val.length ≤ c.closing.val.length + 1 ⦄ := by
  unfold Coordinator.close_of
  rcases o with _ | f
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact ⟨rfl, by simp, ⟨same_refl c, hc, rfl⟩, by simp⟩
  · simp only [branch_some, bind_tc_ok, array_eq]
    have e : (live f).of.key.1 = bytes g.val ↔ f.of.batch = g := batch_eq f.of g
    by_cases k : f.of.batch = g
    · simp only [k, decide_true, if_true]
      step as ⟨d, hd, hl⟩
      refine ⟨by simp [Option.filter, e, k], by simp, ?_, by omega⟩
      simpa [Option.filter, e, k, Board.closeIf] using hd
    · simp only [k, decide_false, Bool.false_eq_true, if_false, spec_ok]
      refine ⟨by simp [Option.filter, e, k], by simp, ⟨same_refl c, hc, ?_⟩, by simp⟩
      simp [Option.filter, e, k, Board.closeIf]

theorem take_back_spec (c : Coordinator) (g : Array U8 64#usize) (names : Slice items.Name) (hc : FitCoordinator c)
    (h : c.items.val.length + c.dropped.val.length + c.ready.val.length + c.closing.val.length < 2 ^ 31) (hn : names.val.length ≤ 448) :
    Coordinator.take_back c g names ⦃ c' => Becomes c c' ((board c).takeBack (bytes g.val) (names.val.map nameId)) ∧
      c'.items.val.length + c'.dropped.val.length ≤ c.items.val.length + c.dropped.val.length + 448 ⦄ := by
  unfold Coordinator.take_back
  have big := @usize_big
  step as ⟨kept, v, hv, hk⟩
  have : kept.val.length ≤ c.ready.val.length := by rw [hk, List.length_reverse]; exact List.length_filter_le ..
  step as ⟨u, v1, hu, h1⟩
  have r1 : v1.val.map due = (board c).ready.filter (·.key.1 ≠ bytes g.val) := by
    rw [h1, hv, hk]
    simp only [List.nil_append, List.reverse_reverse, board, List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp [batch_eq]
  have f0 : FitCoordinator { c with ready := v1, ahead := none } :=
    ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts,
      fun a m => hc.ready a (List.mem_of_mem_filter (r1 ▸ (show a ∈ v1.val.map due from m))), hc.current, by simp, hc.macs, hc.work, hc.ended⟩
  refine spec_bind (close_of_spec _ c.ahead g f0 (by simp; omega)) fun ⟨o1, d⟩ ⟨e1, m1, ⟨s1, f1, b1⟩, l1⟩ => ?_
  dsimp only at l1 ⊢
  have cur : d.current.map live = (board c).current := by
    have := congrArg Board.current b1; rw [closeIf_eq] at this; exact this
  have f2 : FitCoordinator { d with current := none, ahead := o1 } :=
    ⟨f1.group, f1.key, f1.limits, f1.roles, f1.approvers, f1.asked, f1.parts, f1.ready, by simp,
      fun x m => by have := hc.ahead x (m1 x m); rw [show d.group = c.group from s1.1]; exact this, f1.macs, f1.work, f1.ended⟩
  refine spec_bind (close_of_spec _ d.current g f2 (by simp; omega)) fun ⟨o3, d2⟩ ⟨e3, m3, ⟨s3, f3, b3⟩, l3⟩ => ?_
  dsimp only at l3 ⊢
  have b2 : board { d with current := none, ahead := o1 } = { board d with current := none, ahead := o1.map live } := rfl
  have b0 : board { c with ready := v1, ahead := none } = { board c with ready := v1.val.map due, ahead := none } := rfl
  rw [b2, b1, b0, cur, e1, r1, closeIf_eq, closeIf_eq] at b3
  have li : d2.items.val.length = c.items.val.length := by
    have := congrArg (fun b => b.items.length) b3
    simpa [freedBy_length, board] using this
  have ld : d2.dropped.val.length = c.dropped.val.length := by
    have := congrArg (fun b => b.dropped.length) b3
    simpa [board] using this
  step with list_unknown_spec d2.items.deref names d2.dropped (by omega) as ⟨w, ew, w1, w2⟩
  step as ⟨v2, v3, hr⟩
  obtain ⟨t1, t2, t3⟩ := takens (names.val.map nameId) (d2.items.val.map known, w.val.map nameId)
  rw [← hr] at t1 t2 t3
  simp only [List.length_map] at t1 t2
  refine ⟨⟨s1.trans s3, ⟨f3.group, f3.key, f3.limits, f3.roles, f3.approvers, ⟨f3.asked.1, f3.asked.2.trans (w1.trans t2)⟩,
    fun x m => f3.parts x (t3 x m), f3.ready, fun x m => ?_, f3.ahead, f3.macs, f3.work, f3.ended⟩, ?_⟩, by omega⟩
  · have := f1.current x (m3 x m); rw [show d2.group = d.group from s3.1]; exact this
  · have b4 : board { d2 with items := v2, dropped := v3, current := o3 } =
        { board d2 with items := v2.val.map known, dropped := v3.val.map nameId, current := o3.map live } := rfl
    have i2 : d2.items.val.map known = (board d2).items := rfl
    have i3 : d2.dropped.val.map nameId = (board d2).dropped := rfl
    rw [ew, deref_val, i2, i3, b3] at hr
    rw [b4, b3, e3, cur, Board.takeBack, drops_eq, Board.listUnknown, closeIf_eq, closeIf_eq]
    dsimp only at hr ⊢
    have a0 : c.ahead.map live = (board c).ahead := rfl
    rw [a0] at hr ⊢
    rw [← hr]

theorem fail_spec (c : Coordinator) (hc : FitCoordinator c)
    (h : c.items.val.length + c.dropped.val.length + c.ready.val.length + c.closing.val.length < 2 ^ 31) :
    Coordinator.fail c ⦃ c' => Becomes c c' (board c).fail ⦄ := by
  unfold Coordinator.fail
  have big := @usize_big
  step as ⟨d, hd⟩
  subst hd
  simp only [core.option.Option.take]
  set d : Coordinator := { c with work := none, approved := none, macs := alloc.vec.Vec.new _, ended := none } with hd
  have f0 : FitCoordinator d :=
    ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, hc.ready, hc.current, hc.ahead, .inl rfl, by simp [d], by simp [d, board]⟩
  have b0 : board d = { (board c).unapprove with work := none, ended := none } := rfl
  have first : (match c.ended with
      | none => ok d
      | some p => let (g, names) := p; Coordinator.take_back d g (alloc.vec.Vec.deref names) : Result Coordinator) ⦃ d2 =>
        Becomes c d2 ((board c).ended.elim (board d) fun x => (board d).takeBack x.1 x.2) ∧
        d2.items.val.length + d2.dropped.val.length ≤ c.items.val.length + c.dropped.val.length + 448 ⦄ := by
    rcases e : c.ended with _ | ⟨g, names⟩
    · exact (spec_ok _).mpr ⟨⟨same_refl c, f0, by simp [board, e]⟩, Nat.le_add_right ..⟩
    · refine spec_mono (take_back_spec d g _ f0 h (by simpa using hc.ended (bytes g.val, names.val.map nameId) (by simp [board, e]))) fun d2 ⟨⟨a, b, k⟩, l⟩ => ⟨⟨a, b, ?_⟩, l⟩
      rw [k]; simp [board, e]
  refine spec_bind first fun d2 ⟨⟨s2, f2, b2⟩, l2⟩ => ?_
  step as ⟨v, v1, hv⟩
  obtain ⟨e, m, l⟩ := hv (board d2) rfl rfl
  refine ⟨s2, ⟨f2.group, f2.key, f2.limits, f2.roles, f2.approvers, ⟨f2.asked.1, f2.asked.2.trans l⟩, fun x mx => ?_, f2.ready, f2.current,
    f2.ahead, f2.macs, f2.work, f2.ended⟩, ?_⟩
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 mx
    exact f2.parts _ (List.mem_map_of_mem (m y my))
  · rw [Board.fail, ← b0, ← b2, e]; rfl

theorem discard_spec (c : Coordinator) (hc : FitCoordinator c) (h : c.items.val.length + c.spent.val.length < 2 ^ 31) :
    Coordinator.discard c ⦃ c' => Becomes c c' (board c).discard ⦄ := by
  unfold Coordinator.discard
  have big := @usize_big
  step as ⟨v, v1, hv, h1⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step as ⟨d, hd⟩
  subst hd
  refine ⟨same_refl c, ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, ⟨hc.asked.1.trans (by simp [h1]), hc.asked.2⟩, by simp [board, hv],
    by simp [board], by simp, by simp, .inl rfl, by simp, by simp [board]⟩, ?_⟩
  simp [board, Board.discard, Board.unapprove, hv, h1, known, strings, Function.comp_def]

end Refine.NunatakCores.Proof.Coord
