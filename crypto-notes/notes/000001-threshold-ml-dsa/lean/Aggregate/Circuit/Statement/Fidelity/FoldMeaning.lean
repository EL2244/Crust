import Aggregate.Circuit.Statement.Fidelity.Fold
import Aggregate.Circuit.Statement.Fidelity.Walk
import Aggregate.Inner.Statement.FoldGame
/-! # The fold of claims inside the outer circuit

This module states what the circuit's rows force for item 4 of the outer relation: the accumulator in the statement is
the output of the fold of claims in section 8 of specs/aggregate-proof-system.md. It defines how the claims are
spelled as limbs, cut into runs and absorbed into the inner hash's transcript, and it defines the rounds from the draw
of gamma on. It states that the rows force this run. It states that the fold takes these steps and that each draw
starts a round, provided four uniform words give a uniform element. It also states that a chain of hash inputs that
carries the rounds yields the fold's point and last check, and that the words absorbed after `J` and before gamma and
the words `kk` with the claims fix each other, for one count of claims, one count of coordinates and one length of
`kk`. -/
open Compressed

open Finset Classical

namespace Aggregate.Iop.Fidelity.Fold

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle Aggregate.Iop.FoldGame

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

/-- The element whose limbs are the list `e`, read in the model `X` and carried into the field `E` by `φ`. -/
def el (e : List K) : E := φ (elem X e)

/-- For each claim `j`, `ls j` lists one limb list for each of P_j[NV-1], ..., P_j[0] and then v_j, in that order. Each
limb list has four limbs and reads by `el` as the element it stands for. -/
def Spelled {J n : ℕ} (P : Fin J → Fin n → E) (v : Fin J → E) (ls : Fin J → List (List K)) : Prop :=
  ∀ j, List.Forall₂ (fun x e => e.length = 4 ∧ el X φ e = x) ((List.ofFn (P j)).reverse ++ [v j]) (ls j)

/-- The runs that the fold absorbs, claim by claim. Each claim's list `ls j` is cut into runs of four consecutive
elements, and the last run may be shorter. Each run is flattened into its words. -/
def pieces {J : ℕ} (ls : Fin J → List (List K)) : List (List K) :=
  (List.ofFn ls).flatMap fun l => (chunks 4 l.length l).map List.flatten

/-- The transcript machine just before gamma is drawn. It starts as `Mach.init` under `salt` with tag `lv + 1` (a sum in
`K`, the XOR of words in a binary field), absorbs the word of `J` and the words `kk`, and runs a Boundary. Then, for
each run of `pieces ls` in order (at most four elements of one claim), it absorbs the run's words and runs a Boundary. -/
def opened (salt : ℕ → K) (lv : K) (kk : List K) {J : ℕ} (ls : Fin J → List (List K)) : Mach K :=
  (pieces ls).foldl (fun m ws => (m.absorbAll X ws).boundary X)
    (((Mach.init X salt (lv + 1)).absorbAll X (X.wd J :: kk)).boundary X)

/-- The steps after `gamma` for `n` free coordinates. Each round reads two elements `c0, c2` as eight words and draws one
challenge from four words. The list ends by reading the value `v` as one element, followed by a Boundary. -/
def later : ℕ → List (Step K)
  | 0 => [.msg [.e 1, .boundary] (el X φ)]
  | n + 1 => .msg [.e 2] (fun ws => (el X φ (ws.take 4), el X φ (ws.drop 4))) ::
      .draw [4] [] (el X φ) :: later n

/-- The steps of the fold from `gamma` on. A draw of four words gives `gamma`, and then `later` runs with `n` rounds. -/
def steps (n : ℕ) : List (Step K) := .draw [4] [] (el X φ) :: later X φ n

/-- The fold of the claims `(P j, v j)` under `salt`, with transcript tag `lv + 1` and key words `kk`, returns `out` and
leaves the machine `m`. It requires 1 <= `J` < 2^16 and some limb lists `ls` that spell the claims, such that
`foldTree` runs on `steps` from the machine `opened` and gives `out` and `m`. `S` holds the coordinates whose eq
factors the final check includes. -/
def Folds [Fintype E] (MU M Cz : ℕ) (S : Finset (Fin (MU + M + 6))) (salt : ℕ → K) (lv : K)
    (kk : List K) {J : ℕ} (P : Fin J → Fin (MU + M + 6) → E) (v : Fin J → E)
    (out : (Fin (MU + M + 6) → E) × E) (m : Mach K) : Prop :=
  (1 ≤ J ∧ J < 2 ^ 16) ∧ ∃ ls, Spelled X φ P v ls ∧
    Runs X (foldTree S (zOf MU M Cz) (order MU M Cz) P v) (steps X φ (order MU M Cz).length)
      (opened X salt lv kk ls) out m

variable (σ : ℕ → K)

/-- The accumulator as the statement holds it, read from the words that `σ` assigns. Element `i` takes the four statement
words from 32 + 4 i, low limb first. Coordinate `k` of the point is element n - 1 - k, and the value is element `n`. -/
def acc (n : ℕ) : (Fin n → E) × E :=
  let at' (i : ℕ) := el X φ ((List.range 4).map fun l => σ (stmt (32 + 4 * i + l)))
  (fun k => at' (n - 1 - k), at' n)

/-- Claims that any words meeting the rows of `fold` satisfy five conditions, when `X.wd 0 = 0`. Each claim has `MU + M +
6` coordinates, `level` and `key` are words, and each `P j` holds the constants at the fixed coordinates. Statement
words 23 to 31 are zero. For every `S` that contains all free coordinates, `Folds` holds with the salt from statement
words 16 on. In that run the output is the accumulator `acc` from statement word 32 on, and the end machine is the one
that the words record. -/
def RowsStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Field R] [Field E] [Fintype E] [Algebra K R] [Algebra K E]
    (X : Model K R) (φ : R →ₐ[K] E) (σ : ℕ → K) (MU M Cz : ℕ) (level : Lc R) (key : List (Lc R))
    (claims : List (Claim R)), X.wd 0 = 0 →
    let P (j : Fin claims.length) (k : Fin (MU + M + 6)) := Walk.val φ σ (claims[j].1.getD k [])
    let v (j : Fin claims.length) := Walk.val φ σ claims[j].2
    Spec X σ (fold X.O ⟨MU, M, 4⟩ Cz level key claims) fun t =>
      (∀ c ∈ claims, c.1.length = MU + M + 6) ∧ (∀ a ∈ level :: key, IsWord σ a) ∧
      (∀ j, Held (zOf MU M Cz) (P j)) ∧ (∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0) ∧
      ∀ S, (∀ k, zOf MU M Cz k = none → k ∈ S) →
        Folds X φ MU M Cz S (fun l => σ (stmt (16 + l))) (vk σ level) (key.map (vk σ)) P v
          (acc X φ σ (MU + M + 6)) (view X σ t)

/-- Claims that `foldTree` follows the listing `steps`, and that `Sound 1` holds for those steps, so each draw starts a
round. The hypothesis is that `el` maps four uniform words to a uniform element of `E`. -/
def StepsStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Fintype K] [Field R] [Field E] [Fintype E] [Algebra K R] [Algebra K E]
    (X : Model K R) (φ : R →ₐ[K] E) (ι : Type) [Fintype ι] (J : ℕ) (S : Finset ι)
    (fix : ι → Option Bool) (ord : List ι) (P : Fin J → ι → E) (v : Fin J → E),
    Law 4 (el X φ) (PMF.uniformOfFintype E) →
    Follows (foldTree S fix ord P v) (steps X φ ord.length) ∧ Sound 1 (steps X φ ord.length)

variable {T : Sorts} (F : Reader T E) (D : DB (Cell T) T.Val)

/-- A chain of cells carries a list of rounds, each a message and a stream of 224 words, newest first. `first` takes a
start cell, whose drawn value, when `D` holds it, is the element of the first four stream words. `next` extends a
carrying chain by a step cell `(k, m)` when `D` holds the previous last cell, `F.pair m` is the element of the first
four message words paired with the element of the words after them, and the new cell's drawn value, when `D` holds it,
is the element of its first four stream words. -/
inductive Carries : Chain T → List (List K × (Fin 224 → K)) → Prop
  | first (st c) : (∀ u, D (.start st) = some u → F.draw u = el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) →
      Carries (.first st) [c]
  | next {ch older} (k m c) : Carries ch older → (D ch.last).isSome →
      F.pair m = (el X φ (c.1.take 4), el X φ (c.1.drop 4)) →
      (∀ u, D (.step k m) = some u → F.draw u = el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) →
      Carries (.next ch k m) (c :: older)

/-- Claims two things for a run that `Folds` describes. First, its ended calls are one eight-word message for each round,
preceded by the opening calls. These opening calls hold the word of `6 k` with `kk` in blocks of 16, then the runs of
the claims. Second, take any chain that carries these calls. That chain has as many rounds as there are free
coordinates. When `D` holds the value of its last cell, the fold's state has point `out.1`, and `out.2` times the eq
weight of `S` equals the final claim. -/
def CellsStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Field R] [Field E] [Fintype E] [Algebra K R] [Algebra K E]
    (X : Model K R) (φ : R →ₐ[K] E) (T : Sorts) (f : Fold T E) (salt : ℕ → K) (lv : K) (kk : List K)
    (out : (Fin (f.MU + f.M + 6) → E) × E) (m : Mach K),
    Folds X φ f.MU f.M f.Cz f.S salt lv kk f.P f.v out m →
    (∃ ls rs, Spelled X φ f.P f.v ls ∧ rs.length = (order f.MU f.M f.Cz).length ∧
      (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧ m.ended = rs ++
        [(chunks 16 (kk.length + 1) (X.wd (6 * f.k) :: kk) ++ pieces ls).reverse]) ∧
    ∀ (F : Reader T E) (D : DB (Cell T) T.Val) (ch : Chain T),
      Carries X φ F D ch (cells X (ivFs X salt (lv + 1)) m.ended).reverse →
      ch.round = (order f.MU f.M f.Cz).length ∧ ∀ u, D ch.last = some u →
        let s := state F f ch (ch.vals D) (F.draw u)
        out.1 = s.Q ∧ out.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim

/-- Claims that the absorbed words fix the claims and the key words. It assumes one `J`, one number of coordinates `n` and
key words `kk`, `kk'` of equal length. Let `ls` spell `(P, v)` and `ls'` spell `(P', v')`. Then `kk` followed by the
words of `pieces ls` equals the same list for the primed data exactly when `kk = kk'`, `P = P'` and `v = v'`. -/
def ParseStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E] (X : Model K R)
    (φ : R →ₐ[K] E) (J n : ℕ) (P P' : Fin J → Fin n → E) (v v' : Fin J → E)
    (ls ls' : Fin J → List (List K)) (kk kk' : List K),
    Spelled X φ P v ls → Spelled X φ P' v' ls' → kk.length = kk'.length →
    (kk ++ (pieces ls).flatten = kk' ++ (pieces ls').flatten ↔ kk = kk' ∧ P = P' ∧ v = v')

end Aggregate.Iop.Fidelity.Fold
