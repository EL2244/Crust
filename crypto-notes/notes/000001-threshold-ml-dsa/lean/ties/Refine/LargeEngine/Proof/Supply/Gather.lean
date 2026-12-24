import Refine.LargeEngine.Proof.Supply.Kit
import Refine.LargeEngine.Proof.Lanes
/-! Parities, and the words of a part. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

/-- A loop that changes one plane after another. -/
theorem plane_loop {g : Grid} (f : ℕ → ℕ → ℤ) (k : ℕ) (y : Planes Self (UScalar ty))
    (h : Holds ρ y ((⟨g.planes, g.count, fun c => if c < k then f c else g.val c⟩ : Grid).setPlane k (f k))) :
    Holds ρ y ⟨g.planes, g.count, fun c => if c < k + 1 then f c else g.val c⟩ := holds_eq h rfl rfl fun c _ i _ => by
  rw [setPlane_val]
  split
  · subst_vars; simp
  · exact congrFun (if_congr (by omega) rfl rfl) i
theorem parity_spec (B : base.Base Self (UScalar ty)) [L : Laws B ρ] (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) :
    supply.parity B x ⦃ r => Holds .Bit r (parity ρ g) ⦄ := by
  have W : Fact Words64 := ⟨L.words64⟩
  unfold supply.parity
  refine spec_bind (Planes.new_spec _ _ _ (hx.planes ▸ hx.caps.1) (hx.count ▸ hx.caps.2)) fun out ho => ?_
  rw [hx.planes, hx.count] at ho
  unfold supply.parity_loop0
  refine index_loop _ (fun k (s : Planes _ U64) => Holds .Bit s ⟨g.planes, g.count, fun c => if c < k then (parity ρ g).val c else fun _ => 0⟩) _ _ _ _
    (by simp) (holds_eq ho rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · rintro c it it' s hc nx hs
    rw [hx.planes] at hc
    simp only [supply.parity_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Planes.plane_spec B x g hx c hc) fun a ha => spec_bind (Planes.plane_mut_spec _ _ _ hs c hc) fun ⟨u, back⟩ ⟨hu, hb⟩ => ?_
    refine spec_bind (Pₘ := fun r : Slice U64 => Plane .Bit g.count r.val ((parity ρ g).val c.val)) ?_ fun r hr =>
      (spec_ok _).2 ⟨_, rfl, plane_loop (g := .zero g.planes g.count) _ _ _ (hb _ _ hr)⟩
    unfold supply.parity_loop0_loop0
    refine index_loop _ (fun k (r : Slice U64) => Plane .Bit g.count r.val fun i => if i < k then (parity ρ g).val c.val i else 0) _ _ _ _
      (by simp) (plane_congr hu fun _ _ => by simp) ?_ ?_
    · rintro i it it' r hi nx hr
      rw [hx.count] at hi
      simp only [supply.parity_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (L.get a i (hi.trans_le (room ha))) fun v hv => spec_bind (lawsBit.put r i v (hi.trans_le (room hr))) fun r' h' =>
        (spec_ok _).2 ⟨_, rfl, Points.plane_became hr (h'.2 hr.reduced (by simp)) (fun j hj => ?_) fun j hj => ?_⟩
      · rw [hr.inside j hj]
        by_cases e : j = i.val
        · subst e
          simp only [Nat.lt_irrefl, if_false, if_true, Nat.lt_succ_self, Int.cast_zero, zero_add, parity, ha.low hj, hv, Int.cast_natCast]
          exact (ZMod.natCast_eq_natCast_iff' _ _ 2).2 (by omega)
        · rw [if_neg e, add_zero, if_congr (show j < i.val ↔ j < i.val + 1 by omega) rfl rfl]
      · rw [Points.see_outside hr hj, if_neg (by omega), add_zero]
    · rintro it it' r nx hr
      simp only [supply.parity_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, plane_congr hr fun i hi => by rw [if_pos (hx.count ▸ hi)]⟩
  · rintro it it' s nx hs
    simp only [supply.parity_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hs rfl rfl fun c hc i _ => by simp only [if_pos (hx.planes ▸ hc : c < x.planes.val)]⟩
theorem gather_spec (H : base.Held Self (UScalar ty)) [L : HeldLaws H ρ] (x : Planes Self (UScalar ty)) (g : Grid) (d : base.Data) (h : Grid)
    (a b count : Usize) (hx : Holds ρ x g) (hd : IsData d (some (ρ, h))) (hp : g.planes ≤ h.planes) (ha : a.val + count.val ≤ h.count)
    (hb : b.val + count.val ≤ g.count) : supply.gather H x b d a count ⦃ r => Holds ρ r (gather g b.val h a.val count.val) ⦄ := by
  have := L.toLaws
  have := hx.caps.2
  have := hd.caps.2
  unfold supply.gather
  refine spec_bind (seen_spec H d h hd) fun y hy => ?_
  unfold supply.gather_loop
  refine index_loop _ (fun k (s : Planes _ _) => Holds ρ s ⟨g.planes, g.count, fun c => if c < k then (gather g b.val h a.val count.val).val c else g.val c⟩)
    _ _ _ _ (by simp) (holds_eq hx rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · rintro c it it' s hc nx hs
    rw [hx.planes] at hc
    simp only [supply.gather_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Planes.plane_mut_spec _ _ _ hs c hc) fun ⟨u, back⟩ ⟨hu, hk⟩ => spec_bind (Planes.plane_spec _ y h hy.1 c (by omega)) fun v hv =>
      spec_bind (add_lanes_plane _ u v b a count hu hv hb ha (hx.caps.2.trans (by norm_num)) (by omega)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, plane_loop _ _ _ (hk _ _ (plane_congr hr fun i _ => by congr 1; simp only [gather, addAt_val, part_val, part_count, Nat.lt_irrefl, if_false]; congr))⟩
  · rintro it it' s nx hs
    simp only [supply.gather_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_eq hs rfl rfl fun c hc i _ => by simp only [if_pos (hx.planes ▸ hc : c < x.planes.val)]⟩

end Refine.LargeEngine.Proof.Supply
