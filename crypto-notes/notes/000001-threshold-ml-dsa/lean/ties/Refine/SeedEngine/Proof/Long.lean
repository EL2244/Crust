import Refine.SeedEngine.Proof.Long.Keys
import Refine.SeedEngine.Proof.Long.Witness
import Refine.SeedEngine.Proof.Long.Strings
/-! # Long streams -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

theorem kappas_holds : Kappas := long_keys_spec
theorem poursLong_holds : PoursLong := fun W _ _ A form => ⟨reader_new_spec form,
  fun key s => ⟨spare_spec A form key s, spare_wide_spec A form key s⟩, fun _ h => ⟨chunk_spec h,
  fun key first count _ _ sink hc h0 => ⟨pour_spec W A h key first count sink hc h0,
    fun inst _ _ => pour_strings_spec W A h key first count sink hc h0 inst⟩⟩⟩

end Refine.SeedEngine.Proof
