import Refine.NunatakCores.Proof.Coordinator.Carry
/-! # A last digest that the coordinator knows -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

/-- A loop that looks for an entry with this digest. -/
theorem seek {α : Type} (l : Slice α) (key : α → Array U8 64#usize) (g : Array U8 64#usize)
    (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool))
    (hb : ∀ it out, body (it, out) = do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done out)
      | some i => do
        let x ← Slice.index_usize l i
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 (key x) g
        ok (.cont (it', out || b))) :
    loop body (⟨0#usize, Slice.len l⟩, false) ⦃ r => (r = true ↔ ∃ x ∈ l.val, key x = g) ⦄ := by
  refine index_loop _ (fun i (r : Bool) => (r = true ↔ ∃ x ∈ l.val.take i, key x = g)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    simp only [array_eq, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← hx]
    simp [h, or_and_right, exists_or]
  · intro it it' r e h
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simpa using h

theorem flies_spec (f : Option coordinator.Live) (g : Array U8 64#usize) :
    coordinator.flies_in f g ⦃ r => (r = true ↔ ∃ x ∈ f.map live, x.of.key.1 = bytes g.val) ⦄ := by
  rcases f with _ | f
  · simp [coordinator.flies_in]
  · simp [coordinator.flies_in, array_eq, live, due, Carry.digest_inj.eq_iff]

theorem knows_spec (c : Coordinator) (g : Array U8 64#usize) :
    Coordinator.knows c g ⦃ r => (r = true ↔ (board c).Knows (bytes g.val)) ⦄ := by
  unfold Coordinator.knows
  step with flies_spec c.current g as ⟨a, ha⟩
  step with flies_spec c.ahead g as ⟨b, hb⟩
  refine spec_bind (seek c.items.deref (·.«name».batch) g _ fun _ _ => rfl) fun x hx => ?_
  refine spec_bind (seek c.ready.deref (·.batch) g _ fun _ _ => rfl) fun y hy => (spec_ok _).2 ?_
  simp only [Bool.or_eq_true, ha, hb, hx, hy, Board.Knows, board, deref_val, List.mem_map, or_assoc]
  simp [known, due, nameId, Carry.digest_inj.eq_iff]

end Refine.NunatakCores.Proof.Coord
