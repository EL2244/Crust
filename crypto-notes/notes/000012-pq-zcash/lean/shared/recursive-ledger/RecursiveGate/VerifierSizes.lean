import RecursiveGate.RegistryKey
import RecursiveVerifier.CappedNodeText
/-! The verifier's sizes, read off the hashed shape words (first and last level). -/
namespace RecursiveGate
open LedgerRules.BackendDecider
/-- place of the last level; log length of its message -/
def lastE (e : Array Nat) : Nat := 4 * e[7]! + 4
def mJ (e : Array Nat) : Nat := e[0]! + 8 - ((List.range (min e[7]! 13)).map fun l => e[8 + 4 * l]!).sum
def spOf (e : Array Nat) : RecursiveVerifier.NodeText.Sp := let o := lastE e; let n := e[6]! % 2 ^ 32; let mm := min e[o + 6]! 64; let kk := min e[o]! 64
  ⟨e[3]! % 2 = 1, e[6]! / 2 ^ 32, e[0]!, e[1]!, e[4]!, n / 2 ^ mm, e[8]!, e[9]!, e[10]!, e[11]!, kk, e[o + 1]!, e[o + 2]!, e[o + 3]!, e[o + 4]! - 1, mm, mJ e - mm,
    max (lg (max (n + e[o + 4]! - 1) (n + 3 * 2 ^ mm - 1))) (mJ e) - mm, lg (3 * 2 ^ kk)⟩
/-- the words of a narrow shape, from its sizes and the agreement As -/
def codeN (p : RecursiveVerifier.NodeText.Sp) (As : Nat) : Array Nat := #[p.nb, p.R, 1, 2 + p.zk.toNat, p.ns, 1, 2 ^ p.mm * p.H + 2 ^ 32 * p.dm, 2, p.k0, p.d0, p.t0, p.g0, p.kk, p.d1, p.t1, p.g1, p.r + 1, As, p.mm]
#guard let e := #[12, 52, 1, 3, 8, 1, 1 * 2 ^ 32 + 496, 2, 6, 13, 48, 21, 5, 13, 16, 16, 102, 862, 4]; let p := spOf e; codeN p 862 = e ∧ [p.mh, p.mq, p.li] = [5, 6, 7]
end RecursiveGate
