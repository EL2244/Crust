import Refine.SeedEngine.Statement.PartHash
import Refine.SeedEngine.Proof.Hash
/-! # The hash of a part -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.Mldsa (absorb_spec with_spec labelled_spec labelled_eq digest64_spec)

theorem partStarts_spec (r : Usize) (g : Array U8 64#usize) (i : Usize) : hash.part r g i ⦃ x => InPart x r.val (bytes g.val) i.val [] ⦄ := by
  simp only [hash.part, lift, bind_tc_ok]
  step with labelled_spec as ⟨x, hx⟩
  step with with_spec x _ hx as ⟨y, hy⟩
  step with with_spec y _ hy as ⟨z, hz⟩
  step with with_spec z _ hz as ⟨u, hu⟩
  rw [to_slice_val, to_slice_val, to_slice_val, to_slice_val, u16_to_le, UScalar.cast_val_eq] at hu
  have e : le 2 (r.val % 2 ^ UScalarTy.U16.numBits) = le 2 r.val := le_mod 2 r.val
  rw [e] at hu
  have e2 : bytes (Array.make 16#usize [115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8, 105#u8,
    110#u8, 101#u8, 47#u8, 112#u8, 97#u8, 114#u8, 116#u8]).val = text "seed-engine/part" := by decide +kernel
  have e3 : bytes (Array.make 1#usize [UScalar.cast .U8 i]).val = le 1 i.val := by
    rw [← le_mod 1 i.val]
    simp [Array.make, bytes, le_succ, byte, le, UScalar.cast_val_eq, Fin.ofNat]
  rw [e2, e3] at hu
  simpa [InPart] using hu
theorem InPart.absorb {x r g i e} (h : InPart x r g i e) (data : Slice U8) :
    mldsa.keccak.Xof.absorb x data ⦃ y => InPart y r g i (e ++ bytes data.val) ⦄ := by
  step with absorb_spec x data h as ⟨y, hy⟩
  simpa [InPart] using hy
theorem InPart.digest {x r g i e} (h : InPart x r g i e) : mldsa.keccak.Xof.digest64 x ⦃ d => bytes d.val = partHash r g i e ⦄ := by
  step with digest64_spec x h as ⟨d, hd⟩
  rwa [labelled_eq _ _ (by decide +kernel)] at hd
theorem partHashes_holds : PartHashes := ⟨fun r i g => partStarts_spec r g i, fun _ _ _ _ _ h => ⟨InPart.absorb h, InPart.digest h⟩⟩

end Refine.SeedEngine.Proof
