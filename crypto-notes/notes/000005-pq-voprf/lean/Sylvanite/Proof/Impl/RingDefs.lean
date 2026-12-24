import Sylvanite.Spec.Code.RingDefs
import Sylvanite.Proof.Impl.ZqDefs
import Sylvanite.Gen.Ring
import Sylvanite.Proof.Math.Ntt
/-! Vocabulary for the statements about ring.rs. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- `l` holds the reduced coefficients of the ring elements `v`. -/
structure Coefs (q N : ℕ) {k : ℕ} (l : List U64) (v : Fin k → Neg (ZMod q) N) : Prop where
  len : l.length = k * N
  red : Bd q l
  eq : ∀ i : Fin k, cf q N l i = v i

end Sylvanite.Impl
