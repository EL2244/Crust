import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.SchemeEnds
import Sylvanite.Proof.Impl.Api
/-! The verdict on code/bridge and on the choice of scheme. Statements: Spec/Code/{BridgeDefs,SchemeDefs}.lean. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Bridge
open Scheme

/-- For any set of schemes, generator and type of other objects. -/
theorem bridge_verified {S K St Sk E R : Type} (I : scheme.Scheme S K St Sk E) (J : error.Rand R) (X : Type) :
    Codec ∧ Handles X ∧ Fresh I J ∧ ClientOps I J X ∧ ServerOps I J X ∧ System I J X ∧
      (SchemeEnds I → ModuleEnds I J X) :=
  ⟨codec_ok, handles_ok X, fresh I J, clientOps I J X, serverOps I J X, system I J X, fun t => moduleEnds t X⟩

set_option maxRecDepth 4000 in
theorem plain_ends : SchemeEnds plain := plainEnds fun id a b => by
  have i {s : params.Suite} (t : Api.Total s.id) (e : s.id.val = id.val) : Api.Total id :=
    (show s.id = id from UScalar.eq_of_val_eq e) ▸ t
  obtain h | h | h | h : id.val = 2 ∨ id.val = 3 ∨ id.val = 4 ∨ id.val = 5 := by omega
  · exact i SuiteId.P192T.api_noPanic (by rw [h]; decide +kernel)
  · exact i SuiteId.V192.api_noPanic (by rw [h]; decide +kernel)
  · exact i SuiteId.V192T.api_noPanic (by rw [h]; decide +kernel)
  · exact i SuiteId.B192.api_noPanic (by rw [h]; decide +kernel)

/-- client.wasm: no OPRF operation panics. -/
theorem module_plain {R : Type} (J : error.Rand R) (X : Type) : ModuleEnds plain J X := moduleEnds plain_ends X

end Sylvanite.Impl.Bridge
