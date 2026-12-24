import Refine.Registry.Main
import Refine.Registry.Proof.Absent

/-! # The premises of the claims can be met -/

namespace Refine.Registry.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_registry Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity.End Aggregate.Built Rust

/-- ExpandA ends on the key that stands at an offset with no key. -/
theorem absent : Expands absent := absent_expands

set_option maxRecDepth 100000 in
/-- A shard with the one key pk. -/
theorem holds (T) (pk : Common.Bytes) : ∃ S, Holds T [pk] S :=
  ⟨⟨1, fun _ => pk, Registry.absent, fun i => if i < 1 then
    entry pinned (residues (Aggregate.matrices T (Aggregate.Iop.KeyLists.addr ([pk].getD i [])))) else 0⟩,
    rfl, fun i hi => by obtain rfl : i = 0 := (by simpa using hi); rfl, rfl, fun _ => rfl⟩

set_option maxRecDepth 100000 in
/-- If SHA-512 gives zeros, the code commits to a shard that holds this one key. -/
theorem reached : ∃ (h : Common.Bytes → Fin 64 → Fin 256) (X : aggregate_registry.Ext) (keys : Slice (Array U8 1952#usize)),
    (∀ s, X.ext_sha512 s = .ok (arr 64#usize (h (bytes s.val)))) ∧ keys.val.map (bytes ·.val) = [Registry.absent] ∧
      ∀ salt, tree.commitment 8#usize 4#usize salt keys ⦃ r => r matches .Ok _ ⦄ := by
  have whole : Whole (table fun _ _ => 0) Registry.absent := ⟨zero_matrix _, absent⟩
  have len := absent_length
  generalize Registry.absent = pk at whole len
  let X : aggregate_registry.Ext := { ext_sha512 := fun _ => .ok (arr 64#usize fun _ => 0) }
  obtain ⟨a, ha⟩ := one_array 1952#usize pk len
  let keys : Slice (Array U8 1952#usize) := .from [a] (by scalar_tac)
  have e : keys.val.map (bytes ·.val) = [pk] := by
    simp only [keys, Slice.from_val, List.map_cons, List.map_nil, ha]
  refine ⟨fun _ _ => 0, X, keys, fun _ => rfl, e, fun salt => ?_⟩
  obtain ⟨S, hS⟩ := holds (table fun _ _ => 0) pk
  have com := refines.2.1 (fun _ _ => 0) (fun _ => rfl) _ (List.mem_cons_self ..) 8#usize 4#usize salt keys S rfl rfl
    (by simp [keys])
  rw [e] at com
  refine spec_mono (com hS) fun r hr => ?_
  cases r with
  | Ok _ => rfl
  | Err i =>
    have h2 := hr.2
    split at h2
    · obtain e0 : i.val = 0 := Nat.lt_one_iff.1 ‹i.val < [pk].length›
      rw [e0] at h2
      exact absurd whole h2
    · exact absurd absent h2.2

end Refine.Registry.Witness
