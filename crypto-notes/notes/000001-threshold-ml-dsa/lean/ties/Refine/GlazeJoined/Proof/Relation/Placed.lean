import Refine.GlazeJoined.Proof.Relation.Shell
/-! # Each term of a law has its place -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

section
variable {rows : ℕ} {pairs : List (ℕ × ℕ)} {a b : Law}
/-- The laws whose terms lie at the places of the rows and at the listed pairs. -/
def placedIn (rows : ℕ) (pairs : List (ℕ × ℕ)) : Submodule F Law where
  carrier := {g | g.Placed rows pairs}
  zero_mem' := ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  add_mem' := fun {a b} ha hb => ⟨fun p h => by_contra fun n => h (by
      rw [Prod.fst_add, Pi.add_apply, not_not.1 (mt (ha.1 p) n), not_not.1 (mt (hb.1 p) n), add_zero]),
    fun p h => by_contra fun n => h (by
      rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, not_not.1 (mt (ha.2 p) n), not_not.1 (mt (hb.2 p) n), add_zero])⟩
  smul_mem' := fun c a ha => ⟨fun p h => ha.1 p fun z => h (by simp [z]), fun p h => ha.2 p fun z => h (by simp [z])⟩
theorem entry_mem {p : ℕ} (h : p < 17 * rows) : entry p ∈ placedIn rows pairs :=
  ⟨fun q n => by by_contra c; exact n (Pi.single_eq_of_ne (by omega) _), fun _ n => absurd rfl n⟩
theorem const_mem (x : F) : const x ∈ placedIn rows pairs := ⟨fun _ n => absurd rfl n, fun _ n => absurd rfl n⟩
theorem times_mem {p q : ℕ} (h : p % 17 = q % 17 ∧ (p / 17, q / 17) ∈ pairs) : times p q ∈ placedIn rows pairs :=
  ⟨fun _ n => absurd rfl n, fun x n => by
    obtain rfl : x = (p, q) := by_contra fun c => n (Pi.single_eq_of_ne c _)
    exact h⟩
theorem sum_mem' {n : ℕ} {f : ℕ → Law} (h : ∀ i < n, f i ∈ placedIn rows pairs) : ∑ i ∈ range n, f i ∈ placedIn rows pairs :=
  Submodule.sum_mem _ fun i m => h i (mem_range.1 m)
theorem ranged_mem {bit : ℕ → Law} {first n R : ℕ} (h : ∀ i < n, bit (first + i) ∈ placedIn rows pairs) : ranged bit first n R ∈ placedIn rows pairs :=
  sum_mem' fun i hi => Submodule.smul_mem _ _ (h i hi)
end
theorem laws_length (L : Layout) (s G m) : (laws L s G m).length = 364 + L.rows := by
  simp only [laws, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, List.length_ofFn]
theorem key_laws_length (U t) : (keyLaws U t).length = 1290 := by simp only [keyLaws, List.length_append, List.length_map, List.length_range', List.length_ofFn]
theorem pairs_hold {L : Layout} (h : L = narrow ∨ L = wide) : L.bits + 215 ≤ 833 ∧ 533 + L.rows ≤ 833 ∧ (∀ i < 215, ((L.bits + i) / 17, (L.bits + i) / 17) ∈ L.pairs) ∧
    (∀ i < 257, ((272 + i) / 17, (272 + i) / 17) ∈ L.pairs) ∧ ∀ i < 136, (i / 17, i / 17) ∈ L.pairs ∧ (i / 17, (136 + i) / 17) ∈ L.pairs := by
  rcases h with rfl | rfl <;> decide +kernel
theorem laws_mem {L : Layout} (h : L = narrow ∨ L = wide) (s G m) : ∀ g ∈ laws L s G m, g ∈ placedIn 49 L.pairs := by
  obtain ⟨b1, b2, p1, p2, p3⟩ := pairs_hold h
  have := Nat.mod_lt s.attempt (show 0 < 4 by decide)
  simp only [laws, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, List.mem_range, List.forall_mem_ofFn_iff, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩, ?_, ?_, ?_, ?_⟩, fun i => ?_⟩, fun i => ?_⟩, fun i hi => ?_⟩ <;>
  repeat' first
    | with_reducible apply Submodule.sub_mem
    | with_reducible apply Submodule.add_mem
    | with_reducible apply Submodule.smul_mem
    | with_reducible apply const_mem
    | (with_reducible apply ranged_mem); intro _ _
    | (with_reducible apply sum_mem'); intro _ _
    | (with_reducible apply entry_mem); omega
    | (with_reducible apply times_mem); first
      | exact ⟨rfl, p1 _ (by assumption)⟩ | exact ⟨rfl, p2 _ (by assumption)⟩ | exact ⟨rfl, (p3 _ (by omega)).1⟩ | exact ⟨by omega, (p3 _ (by omega)).2⟩
theorem key_laws_mem (U t) : ∀ g ∈ keyLaws U t, g ∈ placedIn 76 keyPairs := by
  have k (t : ℕ) (h : t < 128) : ranged entry (reach t).1 (reach t).2.1 (2 * (reach t).2.2) - const (reach t).2.2 ∈ placedIn 76 keyPairs :=
    Submodule.sub_mem _ (ranged_mem fun i hi => entry_mem (by unfold reach at hi ⊢; split_ifs at hi ⊢ <;> dsimp only at hi ⊢ <;> omega)) (const_mem _)
  simp only [keyLaws, List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff, List.mem_range'_1]
  refine ⟨fun p hp => Submodule.sub_mem _ (times_mem ⟨rfl, List.mem_map.2 ⟨p / 17, List.mem_range.2 (by omega), rfl⟩⟩) (entry_mem (by omega)), fun j => ?_⟩
  refine Submodule.sub_mem _ (Submodule.add_mem _ (entry_mem (by omega)) (sum_mem' fun i _ => Submodule.smul_mem _ _ ?_)) (const_mem _)
  exact Submodule.add_mem _ (k 0 (by omega)) (Submodule.sum_mem _ fun t m => Submodule.smul_mem _ _ (k t (mem_Ico.1 m).2))
theorem key_nodup : keyPairs.Nodup := List.nodup_range.map fun _ _ e => (Prod.mk.inj e).1
theorem laws_placed' : Placed := fun L h => ⟨(spots h).nodup, key_nodup, fun s G m => ⟨laws_length L s G m, laws_mem h s G m⟩,
  fun U t => ⟨key_laws_length U t, key_laws_mem U t⟩⟩

end Refine.GlazeJoined.Rel
