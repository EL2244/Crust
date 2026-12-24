import Meta.Instrument
import Sylvanite.Gen.Error
import Sylvanite.Gen.Api
import Sylvanite.Gen.Shipped
/-! The traces of all functions of code/core, and of the instances that the library uses. -/
open sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
instrument_all
instrument Perm.keccak_rs Hasher.sponge_rs

/-- The traces of the library's SHAKE256. -/
noncomputable def Sylvanite.Leak.Of.shake.tr :=
  @Of.sylvanite_core.Hasher.sponge_rs.tr Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr
