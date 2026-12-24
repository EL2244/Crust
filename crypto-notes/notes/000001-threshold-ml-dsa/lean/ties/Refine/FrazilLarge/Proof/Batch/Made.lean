import Refine.FrazilLarge.Proof.Batch.Unfold
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Program.Kit
/-! # Points, start, step and made -/
noncomputable section
namespace Refine.FrazilLarge.Script
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made Items)
open frazil_large.batch (Builder Batch)
open large_engine.base (Ring Planes Data)
open large_engine.program (Program Plan Wire Shape To Lifted)
open large_engine.run (Run)
open seed_engine (Abort)
open Refine.LargeEngine.Proof
open Refine.LargeEngine.Build (idx vecClone)

theorem branch_ok {α ε : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) = ok (.Continue a) := rfl
theorem branch_err {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem residual_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem map_of_bind {α β : Type} {x : Result α} {k : α → Result β} {f : α → β} (h : ∀ a, k a = ok (f a)) : x >>= k = f <$> x := by
  rw [map_eq_pure_bind]; exact bind_congr h
theorem reads : Reads := by
  intro Self ty H ρ L r w x e
  unfold batch.points
  rw [e, bind_tc_ok]
  rcases x with d | e
  · obtain ⟨o, eo, -⟩ := spec_imp_exists (L.view d)
    simp only [branch_ok, bind_tc_ok, eo]
    rcases o with _ | y
    · exact (spec_ok _).2 ⟨rfl, eo⟩
    · simp only [LargeEngine.Calls.Planes.clone_eq _ _ _ L.clone, bind_tc_ok]
      exact (spec_ok _).2 eo
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
theorem points_err {Self ty} (H : large_engine.base.Held Self ty) {r w e} (h : Run.output r w = ok (.Err e)) : batch.points H r w = ok (.Err e) := by
  simp only [batch.points, h, branch_err, bind_tc_ok, residual_err]
/-- An output that the run shows is read. -/
theorem Shows.read {Self ty} (H : large_engine.base.Held Self (UScalar ty)) {ρ} [L : HeldLaws H ρ] {r} {w : alloc.vec.Vec Wire} (i : Usize) {a n g}
    (h : Shows ρ r w.val i.val a n g) : ∃ u y, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire) w i = ok u ∧
      batch.points H r u = ok (.Ok y) ∧ Holds ρ y g ∧ Shaped ρ y a n := by
  obtain ⟨h1, h2, u, hu, d, e, hd⟩ := h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (L.view d)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (reads H ρ r _ _ e)
  rcases o with _ | y
  · exact absurd hd (ho g)
  obtain ⟨_, ⟨⟩, hy⟩ := (ho.2 _).1 hd
  rcases z with z | z
  · obtain rfl : y = z := by simpa [eo] using hz
    exact ⟨_, y, idx w i lt, ez, hy, shaped_of_eq hy h1 h2⟩
  · simp [eo] at hz

variable [W : Fact Words64]
theorem loads_eq (o : Order) : Order.loads o = ok (decide (Loads o)) :=
  Build.eq_ok (spec_mono (Calls.Order.loads_spec o) fun r h => by simp [← h])
theorem made_err (B : Batch) (e : Abort) (h : ∀ w, Run.output B.run w = ok (.Err e)) (hw : B.wires.val ≠ []) (hp : Seated B.seat.profile) :
    Batch.made B = ok (.Err e) := by
  obtain ⟨f, ef, -⟩ := spec_imp_exists (Calls.Order.fold_spec B.order _ hp)
  unfold Batch.made
  simp only [idx B.wires 0#usize (List.length_pos_iff.2 hw), points_err _ (h _), branch_err, residual_err, loads_eq, ef, bind_tc_ok, ite_self]
theorem made_spec (B : Batch) {key x d} (hk : Listed key) (hp : Part key B.seat.profile) (ho : Bounded B.order) (h : Gave B x)
    (e : Run.digest B.run = ok (.Ok d)) :
    Batch.made B ⦃ r => ∃ m, r = .Ok m ∧ m.order = B.order ∧ m.seat = B.seat ∧ m.digest = d ∧ x m.items ∧ FitMade key m ⦄ := by
  have row : Seated B.seat.profile := ⟨_, hk, hp⟩
  unfold Batch.made
  simp only [Gave] at h
  split <;> rename_i kits
  · obtain ⟨a, b, c, h0, h1, h2, rfl⟩ := (if_pos kits).mp h
    obtain ⟨_, y0, i0, p0, k0, s0⟩ := h0.read onWide 0#usize
    obtain ⟨_, y1, i1, p1, k1, s1⟩ := h1.read onWide 1#usize
    obtain ⟨_, y2, i2, p2, k2, s2⟩ := h2.read onBit 2#usize
    simp only [i0, i1, i2, p0, p1, p2, e, branch_ok, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl, k0, k1, k2⟩, ho, hp, kits, s0, s1, s2⟩
  rw [if_neg kits] at h
  rw [loads_eq, bind_tc_ok]
  by_cases loads : Loads B.order
  · obtain ⟨a, b, h0, h1, rfl⟩ := (if_pos loads).mp h
    obtain ⟨_, y0, i0, p0, k0, s0⟩ := h0.read onSmall 0#usize
    obtain ⟨_, y1, i1, p1, k1, s1⟩ := h1.read onQ 1#usize
    simp only [loads, decide_true, if_true, i0, i1, p0, p1, e, branch_ok, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, _, rfl, k0, k1⟩, ho, hp, loads, s0, s1⟩
  obtain ⟨a, b, c, g, h0, h1, h2, h3, rfl⟩ := (if_neg loads).mp h
  have attempts : Attempts B.order := ho.cases.resolve_right fun c => c.elim loads fun c => kits c.1
  have cb := h1.2.1
  obtain ⟨_, y0, i0, p0, k0, s0⟩ := h0.read onSmall 0#usize
  obtain ⟨_, y1, i1, p1, k1, s1⟩ := h1.read onSmall 1#usize
  obtain ⟨_, y2, i2, p2, k2, s2⟩ := h2.read onQ 2#usize
  obtain ⟨_, y3, i3, p3, k3, s3⟩ := h3.read onBit 3#usize
  obtain ⟨f, ef, hf⟩ := spec_imp_exists (Calls.Order.fold_spec B.order _ row)
  have fold := foldOf_cases B.seat.profile B.order
  have un : (if f > 1#usize then batch.unfold y1 B.order.count f else ok y1) ⦃ u =>
      Holds .Small u (if foldOf B.seat.profile B.order = 1 then b else unfolded b B.order.count.val (foldOf B.seat.profile B.order)) ∧ Shaped .Small u 8
        (64 * if foldOf B.seat.profile B.order = 1 then setsOf B.seat.profile B.order * valuesOf B.seat.profile else B.order.count.val) ⦄ := by
    split <;> rename_i c
    · have c : foldOf B.seat.profile B.order ≠ 1 := by scalar_tac
      rw [if_neg c, if_neg c, ← hf]
      refine spec_mono (unfold_spec y1 b _ f k1 (k1.planes.symm.trans s1.planes) ho.count_le.1 (by omega) ?_) fun u hu => ⟨hu, shaped_of_holds hu⟩
      have := (foldOf_room _ _ c).2
      rw [cb, row.sets_one c, hf, Nat.mul_comm B.order.count.val]; omega
    · have c : foldOf B.seat.profile B.order = 1 := by scalar_tac
      rw [if_pos c, if_pos c, ← Nat.mul_assoc]
      exact (spec_ok _).2 ⟨k1, s1⟩
  obtain ⟨u, eu, ku, su⟩ := spec_imp_exists un
  simp only [loads, decide_false, Bool.false_eq_true, if_false, ef, i0, i1, i2, i3, p0, p1, p2, p3, eu, e, branch_ok, bind_tc_ok, spec_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl, hf, k0, ku, k2, k3⟩, ho, hp, attempts, hf, s0, su, s2, s3⟩

omit W in
theorem push_eq {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 31) : ∃ r, v.push x = ok r ∧ r.val = v.val ++ [x] :=
  spec_imp_exists (alloc.vec.Vec.push_spec v x (by have := usize_big; omega))
omit W in
theorem batches : Batches := by
  intro W
  have : Fact Words64 := ⟨W⟩
  refine ⟨fun sh k ring salt q o s fresh x hs hk part hr e => ?_, fun B => ⟨fun b fresh => ?_, fun e => made_err B e, fun _ _ _ => made_spec B⟩⟩
  swap
  · rw [Batch.step, map_eq_pure_bind]; rfl
  have row : Seated s.profile := ⟨_, hs.group.row, part⟩
  have sz := row.sizes
  dsimp only
  unfold Batch.start
  rcases x with ⟨w, P⟩ | x
  swap
  · simp only [uncurry_apply_pair, e, branch_err, residual_err, bind_tc_ok]
  intro y ey
  rcases y with _ | k'
  · simp only [uncurry_apply_pair, e, ey, branch_ok, bind_tc_ok]
  have among := LargeEngine.Calls.Keys.among_spec k s.profile.terms hk (by omega) (by omega)
  rw [ey, spec_ok] at among
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (selectors_spec s.profile k'.me row (among.2.names.1 ▸ among.2.fit.me))
  have c1 := LargeEngine.Calls.Planes.clone_eq large_engine.base.Small.Insts.CoreCloneClone large_engine.base.Small.Insts.Large_engineBaseBaseU32
    core.clone.CloneU32 (fun _ => rfl) ring
  have c2 := LargeEngine.Calls.Planes.clone_eq large_engine.base.Q.Insts.CoreCloneClone large_engine.base.Q.Insts.Large_engineBaseBaseU32
    core.clone.CloneU32 (fun _ => rfl) sh.vectors.turns
  obtain ⟨kits, count, short⟩ := o
  cases kits
  · obtain ⟨G1, e1, v1⟩ := push_eq (alloc.vec.Vec.with_capacity Data 3#usize) (.Small ring) (by simp [alloc.vec.Vec.with_capacity])
    replace v1 : G1.val = [.Small ring] := v1
    by_cases loads : Loads ⟨false, count, short⟩
    · obtain ⟨G2, e2, v2⟩ := push_eq G1 (.Q sh.vectors.turns) (by simp [v1])
      obtain ⟨G3, e3, v3⟩ := push_eq G2 (.Q z) (by simp [v1, v2])
      refine ⟨G3, by rw [v3, v2, v1, if_pos loads]; exact .cons hr (.cons hs.vectors.turns.1 (.cons hz .nil)), ?_⟩
      simp only [uncurry_apply_pair, e, ey, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, c1, c2, e1, e2, loads_eq, loads, decide_true, if_true,
        large_engine.keys.Keys.impl.me, ez, e3]
      exact map_of_bind fun | .Ok _ => bind_tc_ok .. | .Err _ => by simp only [branch_err, residual_err, bind_tc_ok]
    · refine ⟨G1, by rw [v1, if_neg loads]; exact .cons hr .nil, ?_⟩
      simp only [uncurry_apply_pair, e, ey, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, c1, e1, loads_eq, loads, decide_false]
      exact map_of_bind fun | .Ok _ => bind_tc_ok .. | .Err _ => by simp only [branch_err, residual_err, bind_tc_ok]
  · have loads : ¬ Loads ⟨true, count, short⟩ := fun c => nomatch c.1
    refine ⟨alloc.vec.Vec.with_capacity Data 3#usize, by rw [if_neg loads]; exact .nil, ?_⟩
    simp only [uncurry_apply_pair, e, ey, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, loads_eq, loads, decide_false]
    exact map_of_bind fun | .Ok _ => bind_tc_ok .. | .Err _ => by simp only [branch_err, residual_err, bind_tc_ok]

end Refine.FrazilLarge.Script
