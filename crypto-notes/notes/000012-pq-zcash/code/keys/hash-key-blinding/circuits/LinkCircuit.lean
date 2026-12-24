import Advice.WalletParts
import WordProgramProof.LinkCheck
/-! The link's circuit as the circuit compiler reads it. Nothing here is trusted. -/
namespace LinkCircuit
open CompiledCircuits LedgerRules.ChainCircuits Advice.CircuitText Advice.WalletParts

/-- ports, if the statement has any, lie in the columns from 176 on -/
def circuit (c : Cfg) (s : Stm) : Circuit :=
  ⟨12, 28, 0, 0, fun _ => (0, 0), [{ p := (toProg s []).1, dense := limbs (Tr.oin.flat (Tr.oin.vars (.blank c.P c.r c.d))), fixed := (List.range s.port.length).map fun i => (i, 176 + i) }]⟩
end LinkCircuit
