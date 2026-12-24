import Refine.NunatakCores.Proof.Pool.Sweeps
import Rust.NunatakCores.Funs.Party
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical

namespace Pool
variable {φ : Type} (ρ : pool.Flight → φ)

theorem salt_inner (p : pool.Pool) (start index : Slice U8) (hs : start.val.length = 8) (hi : 2 ≤ index.val.length) :
    party.Party.impl.salt_loop0_loop0 p start index 0#usize ⦃ r =>
      memory ρ ⟨r.1, r.2⟩ = (memory ρ p).dropNamed (bytes start.val, number ((bytes index.val).take 2)) ⦄ := by
  unfold party.Party.impl.salt_loop0_loop0
  have h0 : (0#usize).val < index.val.length := by simp; omega
  have h1 : (1#usize).val < index.val.length := by simp; omega
  have en : number ((bytes index.val).take 2) = index.val[(0#usize).val].val + 256 * index.val[(1#usize).val].val := by
    have : index.val.take 2 = [index.val[(0#usize).val], index.val[(1#usize).val]] :=
      List.ext_getElem (by simp; omega) fun n a b => by
        simp only [List.length_cons, List.length_nil] at b
        rcases n with _ | _ | n <;> first | omega | simp
    rw [← bytes_take, this]
    simp [number, Nat.ofDigits_cons]
  refine spec_mono (sweep_loop ρ _ (·.items.length) (fun m i => ∃ h ∈ m.items[i]?, bytes start.val <+: h.id.1 ∧
    h.id.2 = number ((bytes index.val).take 2)) Memory.drop drop_items ?_ ?_ p) fun _ h => h
  · intro q i hi
    have hi : i.val < q.items.val.length := by simpa using hi
    have hi' : i < alloc.vec.Vec.len q.items := by scalar_tac
    obtain ⟨s, es, hs1, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨8#usize⟩
      q.items.val[i.val].«name».batch.to_slice (by simp))
    have h2 : s.val = start.val ↔ bytes start.val <+: bytes q.items.val[i.val].«name».batch.val := by
      rw [List.prefix_iff_eq_take, ← bytes_take, bytes_inj, hs1, eq_comm]; simp [List.slice, hs]
    obtain ⟨j, ej, hj⟩ := succ_eq i hi q.items.property
    obtain ⟨q', eq', hq'⟩ := spec_imp_exists (drop_item_spec ρ q i hi)
    have big := usize_big
    have b0 := index.val[(0#usize).val].hBounds
    have b1 := index.val[(1#usize).val].hBounds
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (Usize.mul_spec (x := 256#usize) (y := UScalar.cast .Usize index.val[(1#usize).val]) (by scalar_tac))
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (Usize.add_spec (x := UScalar.cast .Usize index.val[(0#usize).val]) (y := a) (by scalar_tac))
    have hb' : b.val = number ((bytes index.val).take 2) := by rw [en, hb, ha]; simp
    simp only [party.Party.impl.salt_loop0_loop0.body, if_pos hi', index_eq _ _ hi, bind_tc_ok, item_at ρ q hi,
      Array.index_SliceIndexRangeToUsizeSlice, slice_eq, slice_index_eq _ _ h0, slice_index_eq _ _ h1, lift, ea, eb, ej, eq', decide_eq_true_eq]
    refine spec_bind (Pₘ := (· = s)) (by erw [es]; exact (spec_ok _).2 rfl) ?_
    rintro _ rfl
    split <;> rename_i c
    · split <;> rename_i d
      · rw [spec_ok]; exact .inl ⟨⟨_, rfl, h2.1 c, by rw [← hb', ← d]; rfl⟩, _, rfl, hq'⟩
      · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, -, h⟩; exact d (UScalar.eq_of_val_eq (hb' ▸ h)), j, rfl, hj⟩
    · rw [spec_ok]; exact .inr ⟨by rintro ⟨_, ⟨⟩, h, -⟩; exact c (h2.2 h), j, rfl, hj⟩
  · intro q i hi
    have hi' : ¬ i < alloc.vec.Vec.len q.items := by simp at hi; scalar_tac
    simp only [party.Party.impl.salt_loop0_loop0.body, if_neg hi']
end Pool

end Refine.NunatakCores
