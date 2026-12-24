import Refine.NunatakCores.Proof.Coordinator.Sums.Add
/-! # The sum of the tops -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof
open Sums

theorem xor_spec (answers : Slice (alloc.vec.Vec U8)) (i len : Usize) (ha : ∀ a ∈ answers.val, i.val + len.val ≤ a.val.length) :
    coordinator.xor answers i len ⦃ r => r.val.length = len.val ∧
      bytes r.val = (cut (strings answers.val) i.val len.val).foldl xorBytes (List.replicate len.val 0) ⦄ := by
  unfold coordinator.xor coordinator.xor_loop0
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨v, hv, _⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => s.val.length = len.val ∧
    bytes s.val = ((cut (strings answers.val) i.val len.val).take k).foldl xorBytes (List.replicate len.val 0)) _ _ _ _ (by simp)
    ⟨by simp [hv], by simp [hv, bytes, byte]⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj : j.val < answers.val.length := by simpa using hj
    have hl := ha _ (List.getElem_mem hj)
    have := answers.val[j.val].property
    simp only [coordinator.xor_loop0.body, e, bind_tc_ok]
    unfold coordinator.xor_loop0_loop0
    refine spec_bind (map_loop (·.val) _ (fun k (x : U8) => x.val = (s.val[k]!).val ^^^ (answers.val[j.val].val[i.val + k]!).val) _ s h1 ?_ ?_) ?_
    · intro k it it' x hk e' h0 h3
      simp only [coordinator.xor_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨a, ea⟩
      subst ea
      step as ⟨z, ez⟩
      step as ⟨c, ec⟩
      step as ⟨d, back, ed, eb⟩
      step as ⟨y, ey⟩
      refine ⟨_, y, rfl, by rw [eb]; simp, ?_⟩
      rw [ey, UScalar.val_xor, ← h3, ed, ec, getElem!_pos x.val _ (by omega), ← ez, getElem!_pos (answers.val[j.val]).val _ (by omega)]
    · intro it it' x e'; simp [coordinator.xor_loop0_loop0.body, e']
    · rintro s' ⟨h3, h4⟩
      refine (spec_ok _).2 ⟨_, rfl, h3, ?_⟩
      rw [List.take_add_one, List.foldl_append, ← h2, List.getElem?_eq_getElem (by simpa [cut, strings])]
      refine List.ext_getElem (by simp [xorBytes, cut, strings]; omega) fun k k1 k2 => Fin.ext ?_
      have k1 : k < len.val := by simpa [h3] using k1
      have := h4 k k1
      rw [getElem!_pos s'.val _ (by omega), getElem!_pos s.val _ (by omega), getElem!_pos (answers.val[j.val]).val _ (by omega)] at this
      have lt : (s'.val[k]'(by omega)).val < 256 := by scalar_tac
      simp only [xorBytes, cut, strings, bytes, Option.toList_some, List.foldl_cons, List.foldl_nil, List.getElem_zipWith, List.getElem_map,
        List.getElem_take, List.getElem_drop, byte_val, Fin.val_ofNat, ← this]
      exact (Nat.mod_eq_of_lt lt).symm
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.xor_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp [cut, strings])] at h2⟩

end Refine.NunatakCores.Proof.Coord
