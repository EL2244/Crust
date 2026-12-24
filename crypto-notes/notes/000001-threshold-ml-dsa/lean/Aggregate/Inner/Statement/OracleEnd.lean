import Aggregate.Inner.Statement.FoldGame
import Aggregate.Outer.Statement.Chains
/-! # The bound y^2 on extraction failure, with no assumed lemma on quantum calls

This module states the bound y^2 on the failure of the extractor, for the inner proofs and for the fold of claims of
section 8 of specs/aggregate-proof-system.md. The bounds assume the caps `P.Caps q d n` on the program, and they
assume no separate lemma on quantum calls. The module also defines the event that a clash occurs, or that a run is
accepted while the extractor fails, and states the same bound for its chance on the measured database. -/
open Compressed

open Classical

namespace Aggregate.Iop.OracleEnd

open Aggregate.Iop.Oracle

variable {T : Sorts}

/-- The event that extraction fails on the database `D`. Either `D` holds a clash (two inputs of the hash with one label
and one digest), or some run `r` is accepted on `D` and the extractor fails on it. The extractor `G.ext` reads the
view of `D` from the input `.first r.chain.start`, which belongs to the start of the run's chain. -/
def ExtFails (G : Game T) (D : DB (Cell T) T.Val) : Prop :=
  G.system.ST D ∨ ∃ r, G.Accepted D r ∧ ¬ G.ext (G.view D (.first r.chain.start))

/-- Consider a game `G` and numbers `N` that satisfy `Rules G N` and `N.Ok`, errors `luck` charged to the calls of `G`,
and a program `P` within the caps `q`, `d`, `n` that starts from a state `ψ` of mass 1. The statement claims that, for
all `a > 0` and `e > 0`, the event `G.Miss` has chance at most y^2. Here y is `yBound N q d n (P.lucky ψ luck) a e`.
No hypothesis on the quantum calls of `P` is assumed beyond these. -/
def DefineWholeStmt : Prop :=
  ∀ (T : Sorts) (W : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype W] [AddCommGroup T.Val]
    (K : ℕ) (G : Game T) (N : Nums) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val W K) (ψ : Reg (Cell T) T.Val W K → ℂ) (q d n : ℕ) (a e : ℝ),
    Rules G N → N.Ok → Charges G luck → P.Caps q d n → mass ψ = 1 → 0 < a → 0 < e →
    P.prob ψ G.Miss ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2

/-- The claim ranges over every game `G`, numbers `N`, program `P`, starting state `ψ` and function `luck`, which gives
the error charged to a call. The game obeys `Rules G N`, the numbers satisfy `N.Ok`, and `luck` satisfies `Charges G
luck`. The program keeps to the caps `q`, `d` and `n`, the state `ψ` has mass 1, and the reals `a` and `e` are
positive. Then the database measured after `P` runs on `ψ` satisfies `ExtFails G` with chance at most y^2, where y is
`yBound N q d n (P.lucky ψ luck) a e`. -/
def DefineExtStmt : Prop :=
  ∀ (T : Sorts) (W : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype W] [AddCommGroup T.Val]
    (K : ℕ) (G : Game T) (N : Nums) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val W K) (ψ : Reg (Cell T) T.Val W K → ℂ) (q d n : ℕ) (a e : ℝ),
    Rules G N → N.Ok → Charges G luck → P.Caps q d n → mass ψ = 1 → 0 < a → 0 < e →
    Chains.measured P ψ (fun _ D => ExtFails G D) ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2

/-- This statement claims two bounds for the fold of claims, which `F` reads over a finite field `E` of characteristic 2.
Both assume `F.Ok G N` and `N.Ok`, a program `P` within the caps `q`, `d`, `n`, a start state `ψ` of mass 1, and `a`,
`e` > 0. The first part covers the inner proofs and the fold together: if `Rules G N` holds and `luck` satisfies
`Charges` for `FoldGame.foldGame F G`, then `FoldGame.Miss F G` has chance at most the square of `yBound N q d n
(P.lucky ψ luck) a e`. The second part covers the fold alone: it gives the same bound with `FoldGame.noLeaves G` in
place of `G` in the charged game and in the event. In place of `Rules G N`, it assumes that `G.dig` takes each given
value with chance at most `N.r2` and that `G.cv` takes each given value with chance at most `N.cc`. -/
def FoldWholeStmt : Prop :=
  (∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (E : Type) [Field E]
    [Fintype E] [CharP E 2] (G : Game T) (F : FoldGame.Reader T E) (N : Nums) (Mem : Type)
    [Fintype Mem] (K : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem K)
    (ψ : Reg (Cell T) T.Val Mem K → ℂ) (q d n : ℕ) (a e : ℝ),
    Rules G N → F.Ok G N → N.Ok → Charges (FoldGame.foldGame F G) luck → P.Caps q d n →
    mass ψ = 1 → 0 < a → 0 < e →
    P.prob ψ (FoldGame.Miss F G) ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2) ∧
  ∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (E : Type) [Field E]
    [Fintype E] [CharP E 2] (G : Game T) (F : FoldGame.Reader T E) (N : Nums) (Mem : Type)
    [Fintype Mem] (K : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem K)
    (ψ : Reg (Cell T) T.Val Mem K → ℂ) (q d n : ℕ) (a e : ℝ),
    (∀ dg, chance {u | G.dig u = dg} ≤ N.r2) → (∀ k, chance {u | G.cv u = k} ≤ N.cc) →
    F.Ok G N → N.Ok → Charges (FoldGame.foldGame F (FoldGame.noLeaves G)) luck →
    P.Caps q d n → mass ψ = 1 → 0 < a → 0 < e →
    P.prob ψ (FoldGame.Miss F (FoldGame.noLeaves G)) ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2

end Aggregate.Iop.OracleEnd
