import LowerBounds.Votes.Statement.Network
import LowerBounds.Votes.Statement.Tuple
/-!
# One hop costs the bytes of a list of signatures

This file joins the count of peers (`LowerBounds.Votes.Network`) and the count of bits (`LowerBounds.Votes.Tuple`) in one model.
That the peers' signing calls are independent is not a premise here. It follows from one hop: while its batches can
still reach the node in time, a peer has heard only from parties that have not yet read the nonces of their calls.
-/
noncomputable section
namespace LowerBounds.Votes.Network
open Classical Finset Common
open scoped ENNReal

variable {N : ℕ} {E X Msg Sig : Type}

/-- The last time at which `i` can send a batch that reaches `P` by time `D` in the calm run. -/
def Chain.last {Ω : Type} (C : Chain N Ω Msg Sig) (i : Fin N) : ℕ := sSup {t | C.calm.arr t i C.P ≤ C.D}

/-- The signing calls that the parties make after their proposals, at most `s` each up to that time. A draw is a pair:
`ν i` holds the nonces of the calls of party `i`, and `e` fixes all else. -/
structure Signing (C : Chain N (E × (Fin N → X)) Msg Sig) (s : ℕ) where
  rest : PMF E
  ρ : E → Fin N → PMF X
  /-- what call `k` of party `i` returns, from what `i` holds at that time and from its own nonces -/
  call : E → Fin N → Fin s → Inbox N Msg → X → Option Sig
  /-- the batches of one peer, read as one string of bits -/
  bits : E → Fin N → (ℕ → Option (ℕ × Msg)) → List Bool
  /-- the signatures that `P` computes from such a string -/
  found : E → Fin N → List Bool → Finset Sig
  /-- given the rest, the parties draw their nonces independently -/
  law : C.μ = rest.bind fun e => (each N (ρ e)).map (Prod.mk e)
  /-- in the calm run a party reads none of these nonces before it is informed -/
  fresh : ∀ e ν ν' x t, ¬ C.Informed C.calm t x →
    C.code (e, ν) x t (C.inbox C.calm (e, ν) t x) = C.code (e, ν') x t (C.inbox C.calm (e, ν) t x)
  /-- `P` computes signatures from the string and the rest -/
  reads : ∀ e ν i w, C.recovers (e, ν) i w = found e i (bits e i w)
  /-- what `P` recovers from a peer in the calm run is new: one of that peer's calls returned it -/
  new : ∀ e ν, ∀ i ∈ C.peers, ∀ σ ∈ C.recovers (e, ν) i (C.late i (C.seen (e, ν))),
    ∃ k, call e i k (C.inbox C.calm (e, ν) (C.last i) i) (ν i) = some σ

variable {C : Chain N (E × (Fin N → X)) Msg Sig} {s : ℕ} (G : Signing C s)

/-- One call returns any one signature with chance at most `p`, whatever the party holds. -/
def Signing.Spread (p : ℝ≥0∞) : Prop := ∀ e i k v σ, (G.ρ e i).toOuterMeasure {a | G.call e i k v a = some σ} ≤ p

/-- The bits that reach `P` by time `D` in the calm run, of all that its peers sent after their proposals. -/
def Signing.received (ω : E × (Fin N → X)) : ℕ := ∑ i ∈ C.peers, (G.bits ω.1 i (C.late i (C.seen ω))).length

/-- **Theorems 1 and 2 together.** A safe node of the class accepts in one hop on at most `B` bits from its peers
with chance at most `C(N - 2, T - 3) ε` and the bound on bits for `T - 2` peers. -/
def ClaimBits : Prop :=
  ∀ (N s T B : ℕ) (E X Msg Sig : Type) (C : Chain N (E × (Fin N → X)) Msg Sig) (G : Signing C s) (ε p : ℝ≥0∞),
    3 ≤ T → T ≤ N → C.OneHop → C.VotesInformed → C.Safe T ε → C.ReadsSignatures → G.Spread p →
    C.Pr (fun ω => C.accepts ω (C.seen ω) ∧ G.received ω ≤ B) ≤
      (N - 2).choose (T - 3) * ε + Tuple.bound (N - 2) s (T - 2) B p

/-- **With silent peers.** A node that also bears any `f` silent peers receives at most `B` bits with chance at most
`(N - 2)(ε + η)` and the bound on bits for all `N - 2` peers. -/
def ClaimBitsEach : Prop :=
  ∀ (N s f B : ℕ) (E X Msg Sig : Type) (C : Chain N (E × (Fin N → X)) Msg Sig) (G : Signing C s) (ε η p : ℝ≥0∞),
    N = 3 * f + 1 → 1 ≤ f → C.OneHop → C.VotesInformed → C.Safe (2 * f + 1) ε → C.ReadsSignatures → C.Live f η →
    G.Spread p → C.Pr (fun ω => G.received ω ≤ B) ≤ (N - 2 : ℕ) * (ε + η) + Tuple.bound (N - 2) s (N - 2) B p

/-- **The table.** With `2^16` calls, `2^10` attempts a call and uniform nonces of 25,600 bits in place of ExpandMask, the bound on bits is at most
`2^(-40)` at these numbers of validators, peers read and bytes. -/
def ClaimTable : Prop :=
  ∀ row ∈ [(25, 15, 47914), (37, 23, 73470), (64, 41, 130972), (100, 65, 207642),
      (25, 23, 73474), (37, 35, 111811), (64, 62, 198069), (100, 98, 313079)],
    Tuple.bound (row.1 - 2) (2 ^ 16) row.2.1 (8 * row.2.2) (2 ^ 10 / 2 ^ 25600) ≤ 1 / 2 ^ 40

end LowerBounds.Votes.Network
