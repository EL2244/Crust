import Refine.SeedEngine.Proof.Draw.Base
/-! # Empty parts, and the marks of regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {T : Type}
/-- The units that a wire reads from its region. -/
def units (n : Node) : ℕ := match n.ring with
  | .Bit => (n.count.val + 63) / 64
  | .K => 4 * n.count.val
  | .F => 11 * n.count.val
  | .L _ => 256 * n.count.val
  | .Six | .Large6 => 6 * n.count.val
  | .P26 => 26 * n.count.val
  | _ => n.count.val
theorem units_eq {n : Node} : units n = pieces n := by
  unfold units pieces; cases n.ring <;> rfl
/-- The place of wire w in its region, if it takes pieces, or their second forms if second is set. -/
def placeOf (P : Plan) (second : Bool) (w : ℕ) : Option Usize := match (node P w).op, second with
  | .Drawn _ a, false | .Second _ a, true => some a
  | _, _ => none
/-- The part for wire w at place a, as both arms make it. -/
def newPart (inst : core.marker.Copy T) (dflt : core.default.Default T) (P : Plan) (planes : Usize) (own : Bool) (w a : Usize)
    (out : alloc.vec.Vec (draw.Part T)) : Result (alloc.vec.Vec (draw.Part T)) := do
  let n2 ← cell P.nodes w
  let n3 ← cell P.nodes w
  let len ← match n3.ring with
    | .Bit => core.num.Usize.div_ceil n2.count 64#usize
    | .Residue => ok n2.count
    | .K => 4#usize * n2.count
    | .F => fq.DEGREE * n2.count
    | .Z _ => ok n2.count
    | .L _ => 256#usize * n2.count
    | .P => ok n2.count
    | .Six => 6#usize * n2.count
    | .Short => ok n2.count
    | .P26 => fp.DEGREE * n2.count
    | .Large => ok n2.count
    | .Large6 => 6#usize * n2.count
  let t ← dflt.default
  let i1 ← planes * len
  let points ← alloc.vec.from_elem inst.cloneInst t i1
  let t1 ← dflt.default
  let i2 ← lift (UScalar.cast_fromBool .Usize own)
  let i3 ← i2 * len
  let values ← alloc.vec.from_elem inst.cloneInst t1 i3
  alloc.vec.Vec.push out { wire := w, «at» := a, len, points, values }
/-- An empty part for its wire. -/
def Fresh (P : Plan) (second : Bool) (planes : ℕ) (own : Bool) (d : T) (p : draw.Part T) : Prop :=
  placeOf P second p.wire.val = some p.at ∧ p.len.val = units (node P p.wire.val) ∧ p.points.val = List.replicate (planes * p.len.val) d ∧
    p.values.val = List.replicate (if own then p.len.val else 0) d
theorem newPart_spec (W : Words64) {P : Plan} (inst : core.marker.Copy T) (dflt : core.default.Default T) {d : T}
    (hd : dflt.default = ok d) (hc : inst.cloneInst.clone d = ok d) (planes : Usize) (h8 : planes.val ≤ 8) (own : Bool) (w a : Usize)
    (hw : w.val < P.nodes.val.length) (lt : (node P w.val).count.val < cap) {second} (ha : placeOf P second w.val = some a)
    (out : alloc.vec.Vec (draw.Part T)) (ho : out.val.length < Usize.max) :
    newPart inst dflt P planes own w a out ⦃ v => ∃ p, v.val = out.val ++ [p] ∧ p.wire = w ∧ Fresh P second planes.val own d p ⦄ := by
  have um := umax W
  obtain ⟨n, en, rfl⟩ := spec_imp_exists (node_at (P := P) w hw)
  rw [cap_eq] at lt
  simp only [newPart, en, bind_tc_ok, hd]
  refine spec_bind (show _ ⦃ (n : Usize) => n.val = units (node P w.val) ∧ n.val < 2 ^ 40 ⦄ from ?_) fun n ⟨n1, n3⟩ => ?_
  · have := Residue.degree_val
    have : fp.DEGREE.val = 26 := by unfold fp.DEGREE; rfl
    cases g : (node P w.val).ring <;> simp only [units, g]
    case Bit | K | L | Six | Large6 => step; omega
    case F => step as ⟨y, hy⟩; rw [Residue.degree_val] at hy; omega
    case P26 => step as ⟨y, hy⟩; rw [this] at hy; omega
    all_goals exact (spec_ok _).2 ⟨rfl, by omega⟩
  have : planes.val * n.val ≤ 8 * n.val := Nat.mul_le_mul_right _ h8
  step as ⟨i1, e1⟩
  step with fromElem_spec _ _ hc as ⟨pts, e2⟩
  step as ⟨i2, e3⟩
  have e3 : i2.val = if own then 1 else 0 := by rw [e3]; cases own <;> simp
  have : i2.val * n.val ≤ Usize.max := by rw [e3]; split <;> omega
  step as ⟨i3, e4⟩
  step with fromElem_spec _ _ hc as ⟨vals, e5⟩
  step as ⟨y, hy⟩
  refine ⟨_, hy, rfl, ha, n1, by rw [e2, e1], ?_⟩
  simp only [e5, e4, e3]
  split <;> simp
/-- parts makes one empty part for each listed wire of the kind, in order. -/
theorem parts_any (W : Words64) {P : Plan} (inst : core.marker.Copy T) (dflt : core.default.Default T) {d : T}
    (hd : dflt.default = ok d) (hc : inst.cloneInst.clone d = ok d) (wires : Slice Usize) (second : Bool) (planes : Usize) (h8 : planes.val ≤ 8)
    (own : Bool) (hw : ∀ w ∈ nats wires.val, w < P.nodes.val.length ∧ (node P w).count.val < cap) :
    draw.parts inst dflt P wires second planes own ⦃ v =>
      v.val.map (·.wire.val) = (nats wires.val).filter (fun w => (placeOf P second w).isSome) ∧
        ∀ p ∈ v.val, Fresh P second planes.val own d p ⦄ := by
  unfold draw.parts draw.parts_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (draw.Part T)) =>
    v.val.map (·.wire.val) = (nats (wires.val.take k)).filter (fun w => (placeOf P second w).isSome) ∧
      ∀ p ∈ v.val, Fresh P second planes.val own d p) _ _ _ _ (by simp) ⟨by simp [nats], by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨I, J⟩
    have hi : i.val < wires.val.length := by simpa using hi
    simp only [draw.parts_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    obtain ⟨hn, lt⟩ := hw w.val (List.mem_map_of_mem (ew ▸ List.getElem_mem hi))
    have hl : x.val.length < Usize.max := by
      have := congrArg List.length I
      have h2 := List.length_filter_le (fun w => (placeOf P second w).isSome) (nats (wires.val.take i.val))
      have := wires.property
      simp only [List.length_map, nats_length, List.length_take] at *
      omega
    have next : nats (wires.val.take (i.val + 1)) = nats (wires.val.take i.val) ++ [w.val] := by
      rw [List.take_succ_eq_append_getElem hi, nats_append, ew]; rfl
    have skip (c : placeOf P second w.val = none) : x.val.map (·.wire.val) =
        (nats (wires.val.take (i.val + 1))).filter (fun w => (placeOf P second w).isSome) ∧ ∀ p ∈ x.val, Fresh P second planes.val own d p :=
      ⟨by rw [next, List.filter_append, ← I]; simp [c], J⟩
    have take {a} (c : placeOf P second w.val = some a) : (do
        let out1 ← newPart inst dflt P planes own w a x
        ok (ControlFlow.cont (β := alloc.vec.Vec (draw.Part T)) (it', out1))) ⦃ r => ∃ s', r = .cont (it', s') ∧
          s'.val.map (·.wire.val) = (nats (wires.val.take (i.val + 1))).filter (fun w => (placeOf P second w).isSome) ∧
          ∀ p ∈ s'.val, Fresh P second planes.val own d p ⦄ := by
      refine spec_bind (newPart_spec W inst dflt hd hc planes h8 own w a hn lt c x hl) ?_
      rintro y ⟨p, hy, rfl, hp⟩
      refine (spec_ok _).2 ⟨_, rfl, by rw [next, List.filter_append, ← I, hy]; simp [c], fun q m => ?_⟩
      rcases List.mem_append.1 (hy ▸ m) with m | m
      · exact J q m
      · exact List.mem_singleton.1 m ▸ hp
    obtain ⟨n, en, rfl⟩ := spec_imp_exists (node_at (P := P) w hn)
    rw [cell] at en
    simp only [en, bind_tc_ok]
    cases op : (node P w.val).op <;> cases second <;> simp only [bind_tc_ok, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;>
      first
        | exact (spec_ok _).2 ⟨_, rfl, skip (by simp [placeOf, op])⟩
        | (have := take (by simp only [placeOf, op]; rfl); simp only [newPart, cell, en, bind_tc_ok, bind_assoc] at this; exact this)
  · rintro it it' x e I
    simp only [draw.parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

theorem use_eq (a b : Use) : program.Use.Insts.CoreCmpPartialEqUse.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [program.Use.Insts.CoreCmpPartialEqUse.eq, read_discriminant, program.Use.read_discriminant]
/-- The marks of the regions of a stream and a name in a range. -/
theorem among_loop {P : Plan} (u : Use) (id a b : Usize) (hb : b.val ≤ P.regions.val.length) (z : alloc.vec.Vec Bool)
    (hz : z.val = List.replicate P.regions.val.length false) :
    draw.draw_among_loop ⟨a, b⟩ P.regions u id z ⦃ v => v.val.length = P.regions.val.length ∧ ∀ r < P.regions.val.length,
      (v.val[r]! = true ↔ a.val ≤ r ∧ r < b.val ∧ (region P r).stream = u ∧ (region P r).name.1 = id) ⦄ := by
  unfold draw.draw_among_loop
  refine span_loop stepsSize _ (fun i (v : alloc.vec.Vec Bool) => v.val.length = P.regions.val.length ∧ ∀ r < P.regions.val.length,
    (v.val[r]! = true ↔ a.val ≤ r ∧ r < i ∧ r < b.val ∧ (region P r).stream = u ∧ (region P r).name.1 = id)) _ _ _ _
    ⟨by simp [hz], fun r hr => by rw [hz]; simp [hr]; omega⟩ ?_ ?_
  · rintro r it it' v h1 h2 n ⟨g1, g2⟩
    have hi : r.val < P.regions.val.length := by omega
    have last (c : Bool) (e : c = true ↔ (region P r.val).stream = u ∧ (region P r.val).name.1 = id) :
        (v.set r c).val.length = P.regions.val.length ∧ ∀ j < P.regions.val.length, ((v.set r c).val[j]! = true ↔
          a.val ≤ j ∧ j < r.val + 1 ∧ j < b.val ∧ (region P j).stream = u ∧ (region P j).name.1 = id) := by
      refine ⟨by simp [g1], fun j hj => ?_⟩
      by_cases d : j = r.val
      · subst d; rw [← e]; simp [g1, hi, h1, h2]
      · rw [show j < r.val + 1 ↔ j < r.val by omega, ← g2 j hj]; simp [List.getElem!_eq_getElem?_getD, Ne.symm d]
    have get : P.regions.index_usize r ⦃ x => x = region P r.val ⦄ := region_at r hi
    simp only [draw.draw_among_loop.body, n, bind_tc_ok, use_eq]
    step with get as ⟨G, hG⟩
    subst hG
    split
    · step with get as ⟨G, hG⟩
      subst hG
      obtain ⟨i, j, e⟩ : ∃ i j, (region P r.val).name = (i, j) := ⟨_, _, rfl⟩
      rw [e] at last ⊢
      step as ⟨_, back, _, q⟩
      exact .inl ⟨_, rfl, q ▸ last _ (by simp_all)⟩
    · simp only [bind_tc_ok]
      step as ⟨_, back, _, q⟩
      exact .inl ⟨_, rfl, q ▸ last _ (by simp_all)⟩
  · rintro it it' v n ⟨g1, g2⟩
    simp only [draw.draw_among_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun r hr => (g2 r hr).trans (and_congr_right fun _ => and_iff_right_of_imp fun c => by omega)⟩

end Refine.SeedEngine.Batch.Proof.Draw
