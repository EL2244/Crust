import Sylvanite.Spec.Final.QuantumWork
import Sylvanite.Spec.Final.QClaims
import Sylvanite.Spec.Leak.QExtra
/-! The work of a simulator and of an adversary that also complete their leakage. -/
namespace Sylvanite.Final
open Quantum Bridge

/-- `Cheap`, with up to `9 c` more hash calls in each call, on strings shorter than `2 ^ 24` bytes. -/
def QSim.CheapAt {Leak} {M : Reg Bytes} (X : QSim (RB Bytes Block) (RB Bytes Block) M Leak) (c u : ℕ) :
    Prop :=
  X.Spends num(nonceBlocks + 2) (2 ^ 39 + num(nonceBlocks + 2) * (c * 9)) ∧ ∃ ready,
    X.Works (fun _ => 1) ready (u * 2 ^ 42) num(nonceBlocks + 11) (fun _ => 68) (2 ^ 47 + 68 * (c * 9)) ∧
    ∀ (v : Bytes → ℕ) x, (∀ b, b.length < 2 ^ 24 → v b ≤ x) → let odd b := if Used b then 0 else v b
    X.Works (Sum.elim (fun _ => 0) (Sum.elim odd fun _ => 0)) ready 0 0 odd (c * x * 9)

variable {M : Reg Bytes} {Leak Leak' : Type}

/-- `B` runs the instruments, queries and hash calls of `A`, and at most `k` more hash calls on strings
shorter than `2 ^ 24` bytes: at any prices, with at most `x` for such a string, it pays at most `k x` more. -/
def Adds {G G' RG RG' α} (A : (Qrom M).Adv G RG α) (B : (Qrom M).Adv G' RG' α) (k : ℕ) : Prop :=
  ∀ (p : (Qrom M).E ⊕ Bytes → ℕ) x m, (∀ b, b.length < 2 ^ 24 → p (.inr b) ≤ x) →
    A.Cost (Sum.elim p fun _ => 0) m → B.Cost (Sum.elim p fun _ => 0) (m + k * x)

/-- The adversaries that the reductions run add `c` hash calls for each check of a request and `8 c` for each check of a key. -/
structure Telling (E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')) (c : ℕ) (M : Reg Bytes) : Prop where
  srv : ∀ {α} (A : (Qrom M).Adv Srv (Srv.Ans Leak') α) n, AtServers A n →
    let k := c * (8 * n.upkeep + n.eval + 9 * n.session)
    Adds A (Tell.srv.told E A) k ∧ Adds A (toldFirst E A) k
  pw : ∀ {α} j (A : (Qrom M).Adv Pw (Pw.Ans Leak') α) n, Within A Pw.srvCalls Pw.cliCalls n →
    Adds A ((Tell.pw j).told E A) (c * (8 * n.upkeep + n.eval + 9 * n.session + 8 * n.load))

end Sylvanite.Final
