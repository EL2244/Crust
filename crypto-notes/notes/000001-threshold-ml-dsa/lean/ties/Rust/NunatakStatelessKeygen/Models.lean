import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Funs
/-! # The calls that leave the translated key generation of the crate nunatak-stateless -/
open Aeneas Aeneas.Std Result
namespace nunatak_stateless

/-- The calls that leave the translated code beside those of `Ext`: the stream of a coin, ML-KEM-1024 and the identity keys. -/
class Outside extends toSigning : Ext where
  coin_stream : Std.Array U8 64#usize → Result mldsa.keccak.Stream
  kem_public : Std.Array U8 64#usize → Result (alloc.vec.Vec U8)
  kem_valid : Slice U8 → Result Bool
  encapsulate : Slice U8 → Std.Array U8 32#usize → Result (Option (alloc.vec.Vec U8 × Std.Array U8 32#usize))
  decapsulate : Std.Array U8 64#usize → Slice U8 → Result (Option (Std.Array U8 32#usize))
  identity_hash : Slice U8 → Result (Std.Array U8 64#usize)
  secret_hash : Slice U8 → Result (Option (Std.Array U8 64#usize))
  sign : Slice U8 → Slice U8 → Std.Array U8 64#usize → Result (Option (alloc.vec.Vec U8))
  verify : Slice U8 → Std.Array U8 64#usize → Slice U8 → Result Bool

variable [X : Outside]
def oracle.coin_stream := X.coin_stream
def ext.kem_public := X.kem_public
def ext.kem_valid := X.kem_valid
def ext.encapsulate := X.encapsulate
def ext.decapsulate := X.decapsulate
def ext.identity_hash := X.identity_hash
def ext.secret_hash := X.secret_hash
def ext.sign := X.sign
def ext.verify := X.verify

end nunatak_stateless
