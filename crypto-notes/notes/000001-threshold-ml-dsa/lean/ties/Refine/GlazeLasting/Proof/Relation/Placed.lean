import Refine.GlazeLasting.Proof.Relation.Lay
/-! # Each term of a law has its place -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

section
variable {W rows : ℕ}
/-- The laws on entries whose terms lie at entries of the rows and at products of the two kinds. -/
def inside : Submodule F Law where
  carrier := {g | (∀ e, g.1 e ≠ 0 → e < 2096) ∧ ∀ x, g.2.1 x ≠ 0 → x.1 = x.2 ∧ (x.1 < 131 ∨ 338 ≤ x.1 ∧ x.1 < 2096) ∨ x.1 < 131 ∧ x.2 = 131 + x.1}
  zero_mem' := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  add_mem' := fun {a b} ha hb => ⟨fun p h => by_contra fun n => h (by
      rw [Prod.fst_add, Pi.add_apply, not_not.1 (mt (ha.1 p) n), not_not.1 (mt (hb.1 p) n), add_zero]),
    fun p h => by_contra fun n => h (by
      rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, not_not.1 (mt (ha.2 p) n), not_not.1 (mt (hb.2 p) n), add_zero])⟩
  smul_mem' := fun c a ha => ⟨fun p h => ha.1 p fun z => h (by simp [z]), fun p h => ha.2 p fun z => h (by simp [z])⟩
theorem entry_in {p : ℕ} (h : p < 2096) : entry p ∈ inside :=
  ⟨fun q n => by by_contra c; exact n (Pi.single_eq_of_ne (by omega) _), fun _ n => absurd rfl n⟩
theorem const_in (x : F) : const x ∈ inside := ⟨fun _ n => absurd rfl n, fun _ n => absurd rfl n⟩
theorem times_in {p q : ℕ} (h : p = q ∧ (p < 131 ∨ 338 ≤ p ∧ p < 2096) ∨ p < 131 ∧ q = 131 + p) : times p q ∈ inside :=
  ⟨fun _ n => absurd rfl n, fun x n => by
    obtain rfl : x = (p, q) := by_contra fun c => n (Pi.single_eq_of_ne c _)
    exact h⟩
theorem sum_in {n : ℕ} {f : ℕ → Law} (h : ∀ i < n, f i ∈ inside) : ∑ i ∈ range n, f i ∈ inside := Submodule.sum_mem _ fun i m => h i (mem_range.1 m)
theorem ranged_in {bit : ℕ → Law} {first n R : ℕ} (h : ∀ i < n, bit (first + i) ∈ inside) : ranged bit first n R ∈ inside :=
  sum_in fun i hi => Submodule.smul_mem _ _ (h i hi)
theorem coefficient_in {t : ℕ} (h : t < 128) : coefficient t ∈ inside := by
  unfold coefficient
  split <;> exact Submodule.sub_mem _ (ranged_in fun i hi => entry_in (by omega)) (const_in _)
theorem mem_pairs (a b : ℕ) (h : a < 6 ∧ (b = a ∨ b = a + 6) ∨ 13 ≤ a ∧ a < rows ∧ b = a) : (a, b) ∈ pairs rows := by
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range, List.mem_range'_1, Prod.mk.injEq]
  rcases h with ⟨h, rfl | rfl⟩ | ⟨h, h', rfl⟩
  exacts [.inl (.inl ⟨_, h, rfl, rfl⟩), .inl (.inr ⟨_, h, rfl, rfl⟩), .inr ⟨_, by omega, rfl, rfl⟩]
theorem moved_placed (h : Known W rows) {g : Law} (m : g ∈ inside) : (moved W g).PlacedOn W rows (pairs rows) := by
  refine ⟨fun p n => ?_, fun x n => ?_⟩
  · have := m.1 _ n
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [entryAt] at this <;> split_ifs at this <;> omega
  · have := m.2 _ n
    refine ⟨?_, mem_pairs _ _ ?_⟩ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [entryAt] at this <;> split_ifs at this <;> omega
end
theorem laws_length (s G m) : (laws s G m).length = 1844 := by
  simp only [laws, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, List.length_ofFn]
theorem laws_in (s G m) : ∀ g ∈ laws s G m, g ∈ inside := by
  simp only [laws, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, List.mem_range, List.forall_mem_ofFn_iff, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩, ?_, ?_, ?_, ?_⟩, fun i => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩,
    fun i hi => ?_⟩ <;>
  repeat' first
    | with_reducible apply Submodule.sub_mem
    | with_reducible apply Submodule.add_mem
    | with_reducible apply Submodule.smul_mem
    | with_reducible apply const_in
    | (with_reducible apply ranged_in); intro _ _
    | (with_reducible apply sum_in); intro _ _
    | (with_reducible apply entry_in); omega
    | (with_reducible apply times_in); omega
    | (with_reducible apply coefficient_in); omega
    | exact Submodule.sum_mem _ fun t m => Submodule.smul_mem _ _ (coefficient_in (mem_Ico.1 m).2)
theorem placed_claim : GlazeLasting.Relation.Placed := by
  intro x hx
  have h : Known x.1 x.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
  exact ⟨fun e he => ⟨(place_facts h e he).1, (place_facts h e he).2.1⟩, (spots h).nodup,
    fun s G m => ⟨laws_length s G m, fun g hg => moved_placed h (laws_in s G m g hg)⟩⟩

end Refine.GlazeLasting.Rel
