import Sylvanite.Spec.Code.NizkPkDefs
/-! Helpers for the tables that `params_pk` builds: the root of unity `primRoot` and the class `clsOf` of an embedding. -/
open Aeneas Aeneas.Std sylvanite_core Finset
namespace Sylvanite.Impl
open Math.PkCert
variable {q : ℕ}
/-- `g^((q-1) / 2^(b+1))`. -/
def primRoot (q g b : ℕ) : ZMod q := (g : ZMod q) ^ ((q - 1) / 2 ^ (b + 1))

/-- The class of embedding `i` (SPEC 8.1). -/
def clsOf (d i : ℕ) : ℕ := if i % d < d / 2 then i % d else d - 1 - i % d

end Sylvanite.Impl
