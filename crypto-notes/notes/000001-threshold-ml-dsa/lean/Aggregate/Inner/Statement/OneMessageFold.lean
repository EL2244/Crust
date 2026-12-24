import Aggregate.Inner.Statement.FoldGame
import Aggregate.Outer.Statement.BaseField
/-! # The fold of five claims for each inner proof, in the extraction game

This module defines the fold of claims of section 8 of specs/aggregate-proof-system.md for a variant in which each
inner proof leaves five claims on fixed tables and no claim on its message table. The first message of the fold holds
the count of claims, the system's key and the data of the claims, with no message digest. The fold reads
no message list and checks its claims against the extension Tab of the tables. The module places the fold inside a
game over inputs of the hash and defines the event that extraction misses. It states that the game keeps its rules and
meets two bounds on the chance of
that event. -/
open Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.OneMessageFold

variable {T : Sorts} {E : Type} [Field E]

/-- A pinned system. `name` is the system's key, `MU`, `M`, `Cz` and `ln` are its column bits, row bits, the
bound CZ on free column coordinates and the size class, and `k` is its count of inner proofs. `key` lists the entries
of its tables, and `S` holds the coordinates whose factors of eq the last check takes. -/
structure Pinned (T : Sorts) (E : Type) where
  name : T.Dig
  (MU M Cz ln k : ℕ)
  key : List (Entry E)
  S : Finset (Fin (MU + M + 6))

/-- The tests on a system: the count `k` of inner proofs is 1 or 4, `Cz` is at most `MU`, and the number `M` of row
coordinates is at least 18. Every free coordinate, one to which `zOf` gives no constant, lies in `S`, the set of
coordinates whose factors of eq the last check of the fold takes. -/
def Pinned.Ok (s : Pinned T E) : Prop :=
  s.k ∈ [1, 4] ∧ s.Cz ≤ s.MU ∧ 18 ≤ s.M ∧ ∀ x, zOf s.MU s.M s.Cz x = none → x ∈ s.S

/-- The content of the first message of a fold. `J` is the count of claims, `name` is the system's key, and
`leaves` gives the claims of each inner proof by its index. -/
structure Opening (T : Sorts) (E : Type) where
  J : ℕ
  name : T.Dig
  leaves : ℕ → InnerClaims E

/-- A fold: a pinned system together with the claims of the inner proofs that its first message names. `leaves` gives the
claims of inner proof `c` for each index `c`. -/
structure Fold (T : Sorts) (E : Type) extends Pinned T E where
  leaves : ℕ → InnerClaims E

/-- The point of claim `j` of the fold. It is the point of claim `j % 5` of inner proof `j / 5`, built by `claim` in the
layout of the system. -/
def Fold.P (f : Fold T E) (j : Fin (5 * f.k)) : Fin (f.MU + f.M + 6) → E :=
  (claim f.MU f.M f.Cz f.ln (j / 5) (f.leaves (j / 5)) (j % 5)).1
/-- The value of claim `j` of the fold. It is the value of claim `j % 5` of inner proof `j / 5`, built by `claim` in the
layout of the system. -/
def Fold.v (f : Fold T E) (j : Fin (5 * f.k)) : E :=
  (claim f.MU f.M f.Cz f.ln (j / 5) (f.leaves (j / 5)) (j % 5)).2

/-- The table that the fold's claims speak of: the extension Tab of the system's tables, summed over the entries in `key`.
A claim (P, v) is true if this function takes the value v at P. -/
def Fold.g (f : Fold T E) : (Fin (f.MU + f.M + 6) → E) → E := entrySum f.MU f.M f.key

/-- How the game reads the inputs of the hash as a fold. `tag` is the transcript tag of the fold and `systems` lists the
pinned systems. `opening` reads a first message as an opening, `pair` reads a round's message as its two coefficients
(c0, c2), and `draw` reads a hash output as an element of the field. -/
structure Reader (T : Sorts) (E : Type) where
  tag : T.Tag
  systems : List (Pinned T E)
  opening : T.Msg → Option (Opening T E)
  pair : T.Msg → E × E
  draw : T.Val → E

/-- The start input `st` admits the fold `f` if its tag is the fold's tag and the pinned system of `f` is listed. Its
message must also open to 5 k claims under the system's key `f.name` and the inner proofs of `f`. -/
def Reader.Admits (F : Reader T E) (st : Start T) (f : Fold T E) : Prop :=
  st.tag = F.tag ∧ f.toPinned ∈ F.systems ∧ F.opening st.msg = some ⟨5 * f.k, f.name, f.leaves⟩

/-- The fold read off a start input: some fold that the input admits, if one exists, and `none` otherwise. -/
noncomputable def Reader.fold (F : Reader T E) (st : Start T) : Option (Fold T E) :=
  if h : ∃ f, F.Admits st f then some h.choose else none

variable (F : Reader T E)

/-- The state of the fold after a chain of hash inputs, where `e` is the draw of the last input and earlier draws come
from `vals` through `F.draw`, with 0 for a missing value. At the first input its draw is the batching challenge gamma,
all free coordinates remain to be bound, the fixed coordinates hold their constants and the claim is the sum of
gamma^j v_j. Each later input binds the next free coordinate to its own draw r and sets the claim to c0 + r (claim +
c2 + r c2), unless no coordinate is left. -/
noncomputable def state (f : Fold T E) :
    Chain T → List (Option T.Val) → E → FoldGame.State (Fin (f.MU + f.M + 6)) E
  | .first _, _, e =>
    ⟨e, order f.MU f.M f.Cz, fill (zOf f.MU f.M f.Cz) bit fun _ => 0, batch e f.v⟩
  | .next ch _ m, vals, e =>
    let s := state f ch vals.tail ((vals.headD none).elim 0 F.draw)
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e, nextClaim s.claim (F.pair m).1 (F.pair m).2 e⟩

variable [Fintype E]

/-- After draw `e` of the last input of the view, the remaining rounds of the fold are doomed. That is, `Doomed` holds for
the rounds left from the state `state`, with the error of a round bounded by `ClaimFold.line E 2` and the test `Holds
f.g`. -/
def doomedAfter (f : Fold T E) (v : View T) (e : E) : Prop :=
  let s := state F f v.chain v.vals e
  Doomed (line E 2) (Holds f.g) (rounds f.S s.γ f.P s.todo s.Q s.claim)

/-- The count of roots that a round of the fold may meet. It is 5 k - 1 for the batching challenge at the first input and
2 for each later round, so the errors are (5 k - 1)/|E| and 2/|E|. -/
def roots (f : Fold T E) : Chain T → ℕ
  | .first _ => 5 * f.k - 1
  | .next _ _ _ => 2

/-- The game `G` extended by the fold, in which a start input of an inner proof keeps every map of `G`, and any other
start input has no message list and no tree. A chain with such a start runs when `F.fold` reads a fold off the start
and the round is at most the length of `order`, its error is `roots` over |E|, and its statement holds when all 5 k
claims are true on Tab. A record with such a start is accepted when `F.Admits` holds for some fold whose free
coordinates are all bound, and the value of Tab at the final point, times `ClaimFold.weight` there, equals the final
claim. -/
noncomputable def foldGame (G : Game T) : Game T :=
  { G with
    room := fun st => if G.inner st then G.room st else 0
    msgPtrs := fun st => if G.inner st then G.msgPtrs st else []
    shape := fun st p => if G.inner st then G.shape st p else none
    caps := fun ch => if G.inner ch.start then G.caps ch else []
    runs := fun ch => if G.inner ch.start then G.runs ch else
      ∃ f ∈ F.fold ch.start, ch.round ≤ (order f.MU f.M f.Cz).length
    line := fun ch => if G.inner ch.start then G.line ch else
      (F.fold ch.start).elim 0 fun f => (roots f ch : ℚ) / Fintype.card E
    before := fun v => if G.inner v.chain.start then G.before v else ∃ f ∈ F.fold v.chain.start,
      Pr (PMF.uniformOfFintype E) {e | ¬ doomedAfter F f v e} ≤ line E (roots f v.chain)
    after := fun v u => if G.inner v.chain.start then G.after v u else
      ∃ f ∈ F.fold v.chain.start, doomedAfter F f v (F.draw u)
    ext := fun v => if G.inner v.chain.start then G.ext v else
      ∃ f ∈ F.fold v.chain.start, ∀ j, Holds f.g (f.P j, f.v j)
    accepts := fun r vals u => if G.inner r.chain.start then G.accepts r vals u else
      ∃ f, F.Admits r.chain.start f ∧ let s := state F f r.chain vals (F.draw u)
        s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧ Holds f.g (s.Q, v)
    holds := fun st com l => if G.inner st then G.holds st com l else
      ∃ f ∈ F.fold st, ∀ j, Holds f.g (f.P j, f.v j) }

/-- The conditions on a reader `F` under the numbers `N`. The field `uniform` says that `F.draw` maps a uniform hash value
to a uniform element of `E`, and `keys` says that two listed systems with the same `name` are equal. The field
`systems` says that each listed system passes `Pinned.Ok`, that (5 k - 1) over the size of `E` is at most `N.κ`, and
that `Cz` + 24 is at most `N.R`. -/
structure Reader.Ok [Fintype T.Val] (N : Nums) : Prop where
  uniform : ∀ e, chance {u | F.draw u = e} = 1 / Fintype.card E
  keys : ∀ s ∈ F.systems, ∀ s' ∈ F.systems, s.name = s'.name → s = s'
  systems : ∀ s ∈ F.systems, s.Ok ∧ ((5 * s.k - 1 : ℕ) : ℚ) / Fintype.card E ≤ N.κ ∧ s.Cz + 24 ≤ N.R

/-- The event that extraction misses. Either the hash records a clash, or the extended game accepts a record whose
statement fails. For an inner proof that means `G.holds` fails, and for a fold that means some claim `i < 5` of some
inner proof `c < k` is false on Tab. -/
def Miss (G : Game T) (D : DB (Cell T) T.Val) : Prop :=
  G.system.ST D ∨ ∃ r, (foldGame F G).Accepted D r ∧
    if G.inner r.chain.start then ¬ G.holds r.chain.start r.com r.named else
      ∃ f, F.Admits r.chain.start f ∧ ∃ c < f.k, ∃ i < 5,
        ¬ Holds (entrySum f.MU f.M f.key) (claim f.MU f.M f.Cz f.ln c (f.leaves c) i)

/-- Two bounds on the probability of the event `Miss F G`. They hold for every finite memory type, every program `P` that
keeps to the caps `q`, `d` and `n`, every starting state `ψ` of mass 1, and every assignment `luck` of errors to calls
that meets `Charges` for `foldGame F G`. First, for all positive reals `a` and `e`, the probability is at most the
square of `yBound N q d n (P.lucky ψ luck) a e`. Second, if `q` is 0, the probability is at most the charged error
`P.lucky ψ luck` plus (`N.β` + 1) `n`^2 `N.r2` / 2. -/
def Bounds [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (G : Game T) (N : Nums) : Prop :=
  ∀ (Mem : Type) [Fintype Mem] (K : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val Mem K) (ψ : Reg (Cell T) T.Val Mem K → ℂ) (q d n : ℕ),
    Charges (foldGame F G) luck → P.Caps q d n → mass ψ = 1 →
    (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ (Miss F G) ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2) ∧
    (q = 0 → P.prob ψ (Miss F G) ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2)

/-- Adding the fold to a game keeps the conditions `Rules`. Let `E` be a finite field of characteristic 2 and let the hash
values form a finite type. If the game `G` meets `Rules` under the numbers `N` and the reader `F` meets `Reader.Ok`
under `N`, then `foldGame F G` meets `Rules` under the same `N`. -/
def FoldRulesStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (E : Type) [Field E] [Fintype E] [CharP E 2] (G : Game T)
    (F : Reader T E) (N : Nums), Rules G N → F.Ok N → Rules (foldGame F G) N

/-- The two bounds of `Bounds F G N` hold for inner proofs together with this fold. The field `E` is finite of
characteristic 2, the inputs of the hash form a finite type, and the hash values form a finite commutative group. The
hypotheses are that the game `G` meets `Rules` under the numbers `N`, that the reader `F` meets `Reader.Ok` under `N`,
and that `N.Ok` holds. -/
def FoldDefineStmt : Prop :=
  ∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (E : Type) [Field E]
    [Fintype E] [CharP E 2] (G : Game T) (F : Reader T E) (N : Nums),
    Rules G N → F.Ok N → N.Ok → Bounds F G N

end Aggregate.Iop.OneMessageFold
