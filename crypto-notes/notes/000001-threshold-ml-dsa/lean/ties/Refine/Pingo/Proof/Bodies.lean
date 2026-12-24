import Refine.Pingo.Proof.Bodies.Lanes
import Refine.Pingo.Proof.Bodies.Weights
/-! # Five short calls meet their laws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Four Bd

theorem laws (hw : Words64) : Laws := {
  xof := fun _ _ h p hp => xof_spec h p hp
  next := fun x => by
    obtain ⟨⟨s, b⟩, e, -⟩ := spec_imp_exists (permute_spec x.state x.between)
    have a : stream.Four.next x ⦃ w y => y = ⟨s, b⟩ ∧ w.val = s.val.take 17 ⦄ := by
      unfold stream.Four.next
      refine head2 e (head (lift_eq _) (spec_bind (split_first_chunk_spec 17#usize s.to_slice) fun o ho => ?_))
      rcases o with _ | ⟨w, r⟩
      · simp at ho
      · exact head2 (show core.option.Option.unwrap (some (w, r)) = ok (w, r) from rfl) ((spec_ok _).2 ⟨rfl, by simpa using ho.2.1⟩)
    refine spec_mono a ?_
    rintro ⟨w, _⟩ ⟨rfl, h⟩
    exact ⟨e, h⟩
  start := fun x st seeds groups => start_spec x st seeds groups
  turn := fun s b room hb => by
    have at' (k : Usize) (hk : k.val < 4) : (b.sets.val[k.val]!).val < s.seeds.length ∧ (b.sets.val[k.val]!).val < s.groups.length := by
      rw [getElem!_pos _ _ (by simpa using hk)]; exact hb _ (List.getElem_mem _)
    have vec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.length) :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]! := by
      have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
        step as ⟨x, hx⟩; rw [hx, getElem!_pos]
      obtain ⟨x, e, rfl⟩ := spec_imp_exists this
      exact e
    unfold seeds.Seeds.start
    have h0 := at' 0#usize (by simp); have h1 := at' 1#usize (by simp); have h2 := at' 2#usize (by simp); have h3 := at' 3#usize (by simp)
    refine head (idx b.sets 0#usize (by simp)) (head (vec _ _ h0.1) (head (idx b.sets 1#usize (by simp)) (head (vec _ _ h1.1)
      (head (idx b.sets 2#usize (by simp)) (head (vec _ _ h2.1) (head (idx b.sets 3#usize (by simp)) (head (vec _ _ h3.1) ?_)))))))
    refine head (idx b.sets 0#usize (by simp)) (head (vec _ _ h0.2) (head (idx b.sets 1#usize (by simp)) (head (vec _ _ h1.2)
      (head (idx b.sets 2#usize (by simp)) (head (vec _ _ h2.2) (head (idx b.sets 3#usize (by simp)) (head (vec _ _ h3.2) ?_)))))))
    refine spec_bind (start_spec _ _ _ _) fun y h => (spec_ok _).2 ⟨rfl, rfl, fun l hl => (h l hl).trans ?_⟩
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  weights := fun π j l t me sets h hT ht hm out hs => weights_spec hw π j l t me sets h hT ht hm out hs }

end Refine.Pingo
