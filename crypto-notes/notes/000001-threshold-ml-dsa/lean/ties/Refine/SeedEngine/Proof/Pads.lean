import Refine.SeedEngine.Proof.Pads.Start
import Refine.SeedEngine.Proof.Pads.Short
import Refine.SeedEngine.Proof.Pads.Wide
/-! # Pads -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

theorem startsPads_holds : StartsPads := fun W k these r room g hn hr =>
  ⟨pads_new_spec W k these r room g hn hr, fun s => pads_covers_spec W k s these r room g hn hr⟩
theorem addsPads_holds : AddsPads := fun W _ _ _ _ i plus h hi =>
  ⟨fun x => add_bytes_spec W i x plus h hi, fun x _ _ hj => ⟨add_values_spec W i x plus h hi hj, add_short_spec W i x plus h hi hj⟩,
    fun x w => add_wide_part_spec W i x w plus h hi⟩

end Refine.SeedEngine.Proof
