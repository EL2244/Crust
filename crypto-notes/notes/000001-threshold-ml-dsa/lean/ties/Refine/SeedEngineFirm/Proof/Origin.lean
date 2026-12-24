import Refine.SeedEngineFirm.Statement.Origin
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngineFirm.Proof.Mirror.Bent
/-! # The call origin -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
namespace Origin

theorem low_one (x : Usize) : le 1 (UScalar.cast .U8 x).val = le 1 x.val := by
  rw [show (UScalar.cast .U8 x).val = x.val % 256 ^ 1 by simp [UScalar.cast_val_eq], le_mod]
theorem low_eight (x : Usize) : le 8 (UScalar.cast .U64 x).val = le 8 x.val := by
  rw [show (UScalar.cast .U64 x).val = x.val % 256 ^ 8 by simp [UScalar.cast_val_eq], le_mod]
theorem two_bytes (a b : U8) : bytes [a, b] = le 1 a.val ++ le 1 b.val := by rw [le_one, le_one]; rfl
theorem three_bytes (a b c : U8) : bytes [a, b, c] = le 1 a.val ++ le 1 b.val ++ le 1 c.val := by rw [le_one, le_one, le_one]; rfl
theorem ring_spec (r : Batch.Ring) : firm.lanes.ring_bytes r ⦃ a => bytes a.val = le 1 (ringCode r).1 ++ le 1 (ringCode r).2 ⦄ := by
  cases r <;> simp only [firm.lanes.ring_bytes, Std.lift, bind_tc_ok, spec_ok, ringCode]
  case Z n | L n => exact (two_bytes _ _).trans (by rw [low_one]; rfl)
  all_goals exact two_bytes _ _
theorem stream_spec (u : Use) : firm.lanes.stream_byte u ⦃ a => a.val = streamCode u ⦄ := by
  cases u <;> exact (spec_ok _).2 rfl
theorem family_spec (y : Family) : firm.lanes.family_parts y ⦃ U k j =>
    U.val = (familyCode y).1 ∧ k.val = (familyCode y).2.1 ∧ le 1 j.val = le 1 (familyCode y).2.2 ⦄ := by
  cases y <;> simp only [firm.lanes.family_parts, Std.lift, bind_tc_ok, familyCode]
  exacts [(spec_ok _).2 ⟨rfl, rfl, rfl⟩, (spec_ok _).2 ⟨rfl, rfl, low_one _⟩, (spec_ok _).2 ⟨rfl, rfl, rfl⟩]
theorem head_spec (kind : U8) (slot count : Usize) (U : U32) :
    firm.lanes.origin_head kind slot count U ⦃ r => bytes r.val = originHead kind.val slot.val count.val U.val ⦄ := by
  unfold firm.lanes.origin_head
  have := usize_big
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp [alloc.slice.Slice.into_vec]; omega)) fun o1 h1 =>
    spec_mono (extend_spec _ _ (by simp [h1, alloc.slice.Slice.into_vec]; omega)) fun o2 h2 => ?_
  simp only [h2, h1, bytes_append, to_slice_val, u32_to_le, low_four, originHead, ← low_one slot, ← two_bytes]
  rfl
theorem at_spec (low : U8) (G : Region) (a : Usize) (ring : Batch.Ring) (count : Usize) :
    firm.lanes.drawn_at low G a ring count ⦃ r => bytes r.val = if G.unit ≠ .Up ∧ G.unit ≠ .Down ∧ G.unit ≠ .Small then
      originHead low.val G.slot.val count.val (familyCode G.family).1 ++ le 1 (familyCode G.family).2.1 ++ le 1 (familyCode G.family).2.2 ++
        le 1 (streamCode G.stream) ++ le 1 (ringCode ring).1 ++ le 1 (ringCode ring).2 ++ le 8 G.start.val ++ le 8 a.val else [] ⦄ := by
  unfold firm.lanes.drawn_at
  refine spec_bind (Pₘ := fun b : Bool => b = false ↔ G.unit ≠ .Up ∧ G.unit ≠ .Down ∧ G.unit ≠ .Small) (by cases G.unit <;> simp) fun b hb => ?_
  cases b
  swap
  · rw [if_pos rfl, if_neg (by simpa using hb)]; exact (spec_ok _).2 rfl
  rw [if_neg nofun, if_pos (hb.1 rfl)]
  have := usize_big
  refine spec_bind (family_spec _) fun ⟨U, k, j⟩ ⟨e1, e2, e3⟩ => spec_bind (head_spec _ _ _ _) fun o h => spec_bind (stream_spec _) fun s hs => ?_
  have l : o.val.length = 10 := by simpa [originHead] using congrArg List.length h
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp [l]; omega)) fun o1 h1 => spec_bind (ring_spec _) fun c hc =>
    spec_bind (extend_spec _ _ (by simp [h1, l]; omega)) fun o2 h2 => spec_bind (extend_spec _ _ (by simp [h2, h1, l]; omega)) fun o3 h3 =>
    spec_mono (extend_spec _ _ (by simp [h3, h2, h1, l]; omega)) fun o4 h4 => ?_
  simp only [h4, h3, h2, h1, bytes_append, to_slice_val, u64_to_le, low_eight, h, hc, ← e1, ← e2, ← e3, ← hs, List.append_assoc]
  rw [← List.append_assoc (le 1 k.val), ← List.append_assoc (_ ++ _), ← three_bytes]
  rfl
theorem drawn_spec (P : Plan) (low : U8) (w : Wire) : firm.lanes.Plan.drawn_origin P low w ⦃ r => bytes r.val = drawnOrigin P low.val w.val ⦄ := by
  unfold firm.lanes.Plan.drawn_origin drawnOrigin
  by_cases hw : w.val < P.nodes.val.length
  · simp only [Terms.node_read hw, bind_tc_ok]
    rw [if_neg (by scalar_tac)]
    cases (node P w.val).op <;> try exact (spec_ok _).2 rfl
    rename_i r a
    by_cases hr : r.val < P.regions.val.length
    · dsimp only
      rw [if_pos (by scalar_tac)]
      step as ⟨G, hG⟩
      rw [hG, region_eq hr]
      exact spec_mono (at_spec ..) fun o ho => by simpa only [hw, hr, true_and] using ho
    · dsimp only
      rw [if_neg (by scalar_tac), if_neg fun c => hr c.2.1]; exact (spec_ok _).2 rfl
  · dsimp only
    rw [if_pos (by scalar_tac)]
    refine (spec_ok _).2 ?_
    split
    · rw [if_neg fun c => hw c.1]; rfl
    · rfl
theorem origin_spec (P : Plan) (w : Wire) : firm.lanes.Plan.origin P w ⦃ r => bytes r.val = origin P w.val ⦄ := by
  unfold firm.lanes.Plan.origin origin
  by_cases hw : w.val < P.nodes.val.length
  · simp only [Terms.node_read hw, bind_tc_ok, if_pos hw]
    rw [if_neg (by scalar_tac)]
    cases (node P w.val).op <;> first | exact drawn_spec P _ _ | exact head_spec ..
  · dsimp only
    rw [if_pos (by scalar_tac), if_neg hw]; exact (spec_ok _).2 rfl
theorem drawn_length (P : Plan) (kind w : ℕ) : drawnOrigin P kind w = [] ∨ (drawnOrigin P kind w).length = 31 := by
  unfold drawnOrigin
  dsimp only
  split
  · split
    · simp [originHead]
    · exact .inl rfl
  · exact .inl rfl
open Mirror in
theorem drawn_bent (P : Plan) (b kind w) : drawnOrigin (bent P b) kind w = drawnOrigin P kind w := by
  unfold drawnOrigin
  dsimp only
  split <;> rename_i e
  · rw [(bent_drawn ..).1 e]; simp only [bent_len, bent_regions, bent_region, bent_ring, bent_count]
  · split
    · next e' => exact absurd ((bent_drawn ..).2 e') (e _ _)
    · rfl
open Mirror in
theorem origin_bent (P : Plan) (b w) : origin (bent P b) w = origin P w := by
  unfold origin
  simp only [bent_len, drawn_bent, bent_slot, bent_count]
  refine if_congr Iff.rfl ?_ rfl
  split <;> rename_i e
  · rw [(bent_ofSet ..).1 e]
  · rw [(bent_low ..).1 e]
  · rename_i e1
    split
    · next e' => exact absurd ((bent_ofSet ..).2 e') (e1 _)
    · next e' => exact absurd ((bent_low ..).2 e') (e _)
    · rfl

end Origin
/-- An origin has 31 bytes at most. -/
theorem origin_length (P : Plan) (w : ℕ) : (origin P w).length ≤ 31 := by
  have d (kind w) : (drawnOrigin P kind w).length ≤ 31 := (Origin.drawn_length P kind w).elim (fun e => by simp [e]) (·.le)
  unfold origin
  dsimp only
  split
  · split
    exacts [by simp [originHead], d _ _, d _ _]
  · simp
theorem origins_holds : Origins := fun P w => ⟨Origin.origin_spec P w, fun b => Origin.origin_bent P b _⟩

end Refine.SeedEngineFirm.Proof
