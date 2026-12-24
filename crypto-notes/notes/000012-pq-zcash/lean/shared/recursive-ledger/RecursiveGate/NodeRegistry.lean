import RecursiveGate.KeyRegistry
import RecursiveGate.RegistryJoin
/-! The hash-signer registry: the registry of the key is the one that the design's tests read. -/
namespace RecursiveGate
open CompiledCircuits.DerivationTables LedgerRules.BackendDecider
def rgH (key : LedgerRules.ChainCircuits.W4) (z : CompiledCircuits.DerivationTables.Fs) : Rg := rgOf key z.k (reg z.b) kids
theorem rgH_ids (key z) : (rgH key z).ids = ids := rfl
theorem fitH {key z} (h : okR key z.k (reg z.b) kids = true) : Fit (rgH key z) z := ⟨rfl, fun i m => by
  obtain ⟨a, b, -⟩ := okB_id (okR_b h) (s := sp z.b i) (List.mem_toArray.2 (List.mem_map_of_mem m))
  have e := (by decide : ∀ i ∈ ids, decide ((shape i)[8]! = 7) = CompiledCircuits.DerivationTables.wide i ∧ cap i + zbE (shape i) = capE (shape i)) i m
  exact ⟨m, a.1, a.2.2.2.2.1.trans e.1, ((congrArg (cap i + ·) b.2.2.2).trans e.2).trans_le b.2.2.1⟩⟩
#print axioms fitH
end RecursiveGate
