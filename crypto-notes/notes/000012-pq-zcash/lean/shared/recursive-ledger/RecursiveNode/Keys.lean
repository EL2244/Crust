import LedgerRules.SpanBlake3Field
import LedgerRules.ClosedConfiguration
import TowerProofs.KeccakMachineWords
import Words.Shake
/-! The frame's four constants, computed: two derived keys, and the trap string SHAKE256(2, "td", chaining value of tag 1032 of (network, chain id)).
    The trap string is the public target of the simulation trapdoor of Feige, Lapidot and Shamir. Nobody generates a secret for it, and whoever found a preimage could forge proofs. -/
namespace CompiledCircuits.FrameRows
open LedgerRules.ChainCircuits LedgerRules.BackendDecider
def kA : Leaf.Dg := encW (of4 (dk "pq shielded testagg" #[]))
def kT : Leaf.Dg := encW (of4 (dk "pq shielded testtd" #[]))
def trap (net : UInt64) (chid : W4) (j : Nat) : Leaf.Dg := let s := Words.shake256 8 ([2, 116, 100] ++ (tagCv net chid 1032).bytes)
  ⟨(s.getD j 0).toBitVec, (s.getD (j + 1) 0).toBitVec, (s.getD (j + 2) 0).toBitVec, (s.getD (j + 3) 0).toBitVec⟩
def keyWs (c : CompiledCircuits.Cfg) : List TowerField.K := kA.l ++ kT.l ++ (trap c.nt c.chid 0).l ++ (trap c.nt c.chid 4).l
end CompiledCircuits.FrameRows
