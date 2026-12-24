import Refine.GlazeSamples.Proof.Values.Witness
/-! # The calls on values, ranges and the witness compute the text -/
noncomputable section
namespace Refine.GlazeSamples.Score.Val
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F fp fourOf ip Canon roundedUp)
open GlazeJoined (Words adjoined residues low high)
open GlazeJoined.Prover hiding equal_spec
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce fp_centred fp_zero secret_new secret_deref)
open Rust.Scalar

theorem limbs_total {S : ℤ} (hs : 2 ^ 28 ≤ S ∧ S < 2 ^ 32) (v : List ℤ) (hv : v.length = 11) : 472 + (((ranges S).zip v).flatMap fun p => p.1.limbs p.2).length = count S := by
  rw [count, first, List.take_of_length_le (ranges_len S).le, List.length_flatMap]
  congr 2
  rw [List.map_congr_left (g := fun p => p.1.weights.length) fun p m => limbs_len (fine hs _ (List.of_mem_zip m).1) _]
  conv_rhs => rw [← List.map_fst_zip (l₁ := ranges S) (l₂ := v) (by rw [hv, ranges_len]), List.map_map]
  rfl
theorem _root_.Refine.GlazeSamples.Score.Values.claim : Values.Claim := fun _ => {
  takes := takes_spec, ranges := ranges_spec, count := count_spec, residue := residue_spec, whole := whole_spec, leaf := leaf_spec
  witness := fun s p O kappa x r hs hf hp hx => spec_mono (witness_spec s p O kappa x r hs hf hp hx) fun ⟨w, off⟩ ⟨h1, h2⟩ => by
    have lg : (gs (input s) (ints kappa.val) (leafOf x) r.val).length = 6 := by simp [gs, (roots_facts _ _).1]
    dsimp only at h1 h2 ⊢
    rw [witness_eq]
    split <;> rename_i c
    · refine ⟨by simpa using h1.2 c, ?_⟩
      rintro _ ⟨⟩
      refine ⟨h2 (h1.2 c), ?_, by simp only [List.length_append, lg]; simp [leafOf, ints], short_of _ _ _ _ _ hf.2.2.2.1 c⟩
      refine Eq.trans ?_ (limbs_total hf.2.2.2.1.2.2.2.2.2.2.2.2 (vals (input s) O (ints kappa.val) (leafOf x) r.val) rfl)
      simp only [front, residues, List.length_append, List.length_map, leaf_len, lg, List.length_replicate, List.length_cons, List.length_nil]
    · exact ⟨by simpa using mt h1.1 c, by simp⟩ }

end Refine.GlazeSamples.Score.Val
