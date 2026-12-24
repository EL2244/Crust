import Refine.SeedEngine.Proof.Draw.Base
import Refine.SeedEngine.Proof.Fields
import Mathlib.Combinatorics.Colex
/-! # The sums are the points of the model -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem testBit_sum {n : ℕ} (s : Finset (Fin n)) (j : ℕ) : (∑ l ∈ s, 2 ^ l.val).testBit j = true ↔ ∃ l ∈ s, l.val = j := by
  have := Finset.toFinset_bitIndices_sum_two_pow (s.map Fin.valEmbedding)
  rw [Finset.sum_map] at this
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, show (∑ l ∈ s, 2 ^ l.val) = ∑ l ∈ s, 2 ^ Fin.valEmbedding l from rfl, this]
  simp
theorem among_sum {n : ℕ} (s : Finset (Fin n)) : among n (∑ l ∈ s, 2 ^ l.val) = s := by
  ext j; simp [among, testBit_sum, Fin.val_inj]
theorem sum_lt {n : ℕ} (s : Finset (Fin n)) : ∑ l ∈ s, 2 ^ l.val < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun h => by
    obtain ⟨l, -, rfl⟩ := (testBit_sum s i).1 h
    exact absurd l.isLt (by omega)
theorem sum_among {n U : ℕ} (h : U < 2 ^ n) : ∑ l ∈ among n U, 2 ^ l.val = U :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 <| by
    rw [testBit_sum]
    refine ⟨fun ⟨l, hl, e⟩ => by simpa [among, e] using hl, fun c => ⟨⟨i, ?_⟩, by simpa [among] using c, rfl⟩⟩
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit c).trans_lt h)

/-- Calls that keep the laws on AES keep them beside a call to_line that returns. -/
theorem aligns_witness {X : Ext} {aes} (A : Aes X aes) :
    Aes { X with ext_to_line := fun _ => ok 0#usize } aes ∧ Aligns { X with ext_to_line := fun _ => ok 0#usize } :=
  ⟨⟨A.new, A.encrypt, A.pour⟩, fun _ => (spec_ok _).2 trivial⟩

theorem inF_inverse (y : Fq) : inF (Ring.inverse y) = Ring.inverse (inF y) := by
  by_cases c : IsUnit y
  · obtain ⟨v, rfl⟩ := c
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map (AdjoinRoot.of _).toMonoidHom v)).symm
  · have : Fact q.Prime := inferInstance
    obtain rfl : y = 0 := by simpa using c
    simp [inF]

theorem pointed : Pointed := by
  refine ⟨fun a U j => ?_, ?_⟩
  · simp only [phi, ← Residue.inF_sub, ← inF_inverse, ← Residue.inF_mul]
    exact map_prod (AdjoinRoot.of _) _ _
  intro k rid G seed hk hs R _ π x hx a piece j hj
  have n31 := hk.valid.2.2.1
  have mem {U : ℕ} : U ∈ nats k.sets.val ↔ U < 2 ^ k.terms.n.val ∧ (among k.terms.n.val U).card = k.terms.f.val ∧ j ∉ among k.terms.n.val U := by
    rw [hk.sets, mem_sets]
    refine and_congr_right fun hU => and_congr (by rw [Rings.members_eq (by omega) hU, Finset.card_map]) ?_
    rw [← hj, Nat.and_two_pow]
    simp [among]
  have nodup : (nats k.sets.val).Nodup := hk.sets ▸ (sets_sorted ..).nodup
  let g (U : ℕ) : R := if InFamily G.family U then phi x a U j * piece (kappa (seed U) G.stream (bytes k.name.val) U rid) else 0
  calc overSets k rid G (fun U κ => phi x a U j * piece κ) = ∑ U ∈ (nats k.sets.val).toFinset, g U := by
        rw [List.sum_toFinset _ nodup, sum_map_range, nats_length, overSets, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi : i < (nats k.sets.val).length := by simpa using hi
        rw [hs, getElem!_pos (List.map seed _) _ (by simpa using hi), List.getElem_map, ← getElem!_pos (nats k.sets.val) i hi]
    _ = _ := by
        refine Finset.sum_bij' (fun U hU => ⟨among _ U, (mem.1 (List.mem_toFinset.1 hU)).2.1⟩) (fun V _ => ∑ l ∈ V.1, 2 ^ l.val) ?_ ?_ ?_ ?_ ?_
        · exact fun U hU => by simpa using (mem.1 (List.mem_toFinset.1 hU)).2.2
        · exact fun V hV => List.mem_toFinset.2 (mem.2 ⟨sum_lt _, by rw [among_sum]; exact V.2, by
            rw [among_sum]; simpa using hV⟩)
        · exact fun U hU => sum_among (mem.1 (List.mem_toFinset.1 hU)).1
        · exact fun V _ => Subtype.ext (among_sum _)
        · intro U hU
          have hU := (mem.1 (List.mem_toFinset.1 hU)).1
          simp only [g, sum_among hU, ← ((joined_holds _ (by omega)).2.2 R π x hx a U hU j).1]
          split <;> simp [mul_comm]

end Refine.SeedEngine.Batch.Proof.Draw
