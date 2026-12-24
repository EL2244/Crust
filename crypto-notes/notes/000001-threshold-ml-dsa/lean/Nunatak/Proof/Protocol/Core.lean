import Nunatak.Proof.Protocol.Hosts
import Nunatak.Proof.Protocol.Couple.Inv
/-! # The core bound of the reduction, for one adversary program

For a fixed seed, matrix, key and named pieces, the run of the protocol's parties is compared with the run of the
simulator above the online game, both on the adversary's program after key generation. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped ENNReal

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (a : Rho × Mat) (s : Pair) (strong : Bool)

/-- The forger of the protocol wins at the end of a run of the real parties. -/
def winR (r : (Bytes × Sig) × State M) : ℝ≥0∞ :=
  ind (acceptsOf H E (PK.of a (image a.2 s)) r.1.1 r.1.2 ∧
    if strong then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ r.2.log.map Prod.fst)

/-- The forger of the online game wins at the end of a run of the simulator above the online game. -/
def winO (r : (Bytes × Sig) × SimState M × Nunatak.State) : ℝ≥0∞ :=
  ind (acceptsOf H E (PK.of a (image a.2 s)) r.1.1 r.1.2 ∧
    (if strong then (r.1.1, some r.1.2) ∉ r.2.2.log else r.1.1 ∉ r.2.2.log.map Prod.fst) ∧ r.2.2.stopped = false)

/-- The pieces of the key in the game: the named ones, and the key less them for `P*`. -/
def piecesOf (c : Corruption) (named : Party → ModPair) : Party → ModPair :=
  update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)

omit [EarlyRule] in
/-- **The core bound.** For one adversary program that makes at most `N` signing requests, the real parties' win is at
most the simulator's win plus `N` times the chance that a false value passes a tag. -/
def CoreBound : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (M : EtaMac) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (named : Party → ModPair) (strong : Bool) (N : ℕ) (p : Prog (Empty ⊕ Ask M) (PReply M) (Bytes × Sig)),
  p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N →
  mean (lawWith (hostR H E c a s (piecesOf s c named)) p ⟨[], [], [], []⟩) (winR H E a s strong) ≤
    mean (lawWith (hostO H E c a s named) p (simStart, Nunatak.State.empty)) (winO H E a s strong) +
      N * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F)
end Nunatak.Protocol
