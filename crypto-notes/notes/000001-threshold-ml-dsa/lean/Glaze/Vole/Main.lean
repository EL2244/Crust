import Glaze.Vole.Statement
import Glaze.Vole.Proof.Figures
import Glaze.Vole.Proof.Run
import Glaze.Vole.Proof.Chain
/-! # Glaze with proofs by vector OLE: the theorems -/
namespace Glaze.Vole.Main

theorem table : Relation.Table := Relation.table
theorem noWrap : Relation.NoWrap := Relation.noWrap
theorem startProver : Columns.StartProver := Columns.startProver
theorem startVerifier : Columns.StartVerifier := Columns.startVerifier
theorem run : Columns.Run := Columns.run
theorem batchProver : Batch.Prover := Batch.prover
theorem batchVerifier : Batch.Verifier := Batch.verifier
theorem shared : Batch.Shared := Batch.shared
theorem keys : Chain.Keys := Chain.keys
theorem complete : Complete := Vole.complete
theorem hides : Hides := Vole.hides
theorem sound : Sound := Vole.sound
theorem short : Short := Vole.short
theorem field5 : Field5 := Vole.field5
theorem codes : Codes := Vole.codes
theorem terms : Terms := Vole.terms
theorem onRelation : OnRelation := Vole.onRelation
theorem onCode : OnCode := Vole.onCode

end Glaze.Vole.Main
