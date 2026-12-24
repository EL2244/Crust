import Refine.SeedEngine.Statement.Long
/-! # The laws on AES can be met -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

/-- Each block cipher has calls that meet the laws, beside any calls for ML-KEM. -/
theorem aes_witness (X : Ext) (aes : Cipher) : ∃ X' : Ext, Aes X' aes ∧ X'.ext_kem_key = X.ext_kem_key ∧
    X'.ext_encapsulate = X.ext_encapsulate ∧ X'.ext_decapsulate = X.ext_decapsulate := by
  refine ⟨{ X with
    ext_Cipher_new := fun key => ok ⟨key.val⟩
    ext_Cipher_encrypt := fun c input _ => ok (.from (input.val.map fun b => arr 16#usize (aes (bytes c.key) (bytes b.val)))
      (by simp))
    ext_Cipher_pour := fun inst c first count sink => handOver inst 8 (counter aes (bytes c.key)) first.val count.val sink },
    ⟨fun _ _ => rfl, fun c input out _ => (spec_ok _).2 ?_, 8, by decide, by decide, fun _ _ _ _ _ _ _ => rfl⟩, rfl, rfl, rfl⟩
  rw [Slice.from_val, List.map_map]
  exact List.map_congr_left fun b _ => bytes_arr 16#usize _

end Refine.SeedEngine.Proof
