import Aggregate.Inner.Statement.FoldGame
import Aggregate.Unregistered.Statement.Games.Message
import Aggregate.Unregistered.Statement.Key.Order
import Aggregate.Unregistered.Statement.KeyTable.Define
/-! # The fold of claims for unregistered keys, as a game on inputs of the inner hash

This module models the fold of claims in the form for unregistered keys (section 6 of specs/unregistered-keys.md, and section
8 of specs/aggregate-proof-system.md). The fold takes 6 k claims on the extension Tab of the tables and reads no
message table. The module extends a game on cells, where a cell is one input of the inner hash: inner proofs keep the
rules of the given game, and every other start cell is read as a fold. Its statements claim that the extended game
meets the round rules `RulesK` when the given game meets them, under further hypotheses
on the reading of cells and on the numeric bounds. Under such hypotheses they also bound the chance of a failed
extraction and the chance of a clash (two cells of one label with one digest), an accepted inner proof for which
`holds` fails, or an accepted fold with a false input claim. -/
open Aggregate.Circuit Aggregate.Circuit.Unregistered Aggregate.Circuit.Unregistered.Gm Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (GameK ViewK RunK RulesK yK)
open Aggregate.Circuit.Unregistered.Gm (claimK tableK)

namespace Aggregate.Iop.FoldGame.Any

variable {T : Sorts} {E : Type} [Field E]

/-- Two byte strings that give one record: the bytes of a public key and the message hash mu. The type does not fix their
lengths. -/
abbrev Pair := List Octet × List Octet

/-- The records of a list of pairs (key bytes, mu), in the order of the list. -/
def rowsOf (L : List Pair) : List Row := L.map fun p => rowOf p.1 p.2

/-- The tests on a fixed system, where `ln` is nu and `M` is MR. The count `k` of inner proofs is 1 or 4, both `ln` + 2
and 20 are at most `Cz`, `Cz` is at most `MU`, and `M` is at least 18. The table entries `key` pass
`MessageClaim.KeyOk`, and each coordinate to which `zOf` gives no constant lies in `S`. -/
def Tested (s : Pinned T E) : Prop :=
  s.k ∈ [1, 4] ∧ s.ln + 2 ≤ s.Cz ∧ 20 ≤ s.Cz ∧ s.Cz ≤ s.MU ∧ 18 ≤ s.M ∧
    MessageClaim.KeyOk s.MU s.ln s.mu s.sl s.cut s.key ∧ ∀ x, zOf s.MU s.M s.Cz x = none → x ∈ s.S

/-- The first message of a fold, as parsed. `J` is the count of claims, `name` is the system's key as a digest, and
`leaves c` holds the data from which the six claims of inner proof c are built. The message holds no message digest. -/
structure Opening (T : Sorts) (E : Type) where
  J : ℕ
  name : T.Dig
  leaves : ℕ → InnerK E

/-- One fold: a fixed system together with its input. The field `leaves c` holds the data of the claims of inner proof c. -/
structure Fold (T : Sorts) (E : Type) extends Pinned T E where
  leaves : ℕ → InnerK E

/-- The point of claim `j` < 6 k, with `MU` + `M` + 6 coordinates. It is the point that `claimK` gives for claim `j` mod 6
of inner proof `j` div 6. -/
def Fold.P (f : Fold T E) (j : Fin (6 * f.k)) : Fin (f.MU + f.M + 6) → E :=
  (claimK f.MU f.M f.Cz f.ln (j / 6) (f.leaves (j / 6)) (j % 6)).1

/-- The value of claim `j` < 6 k. It is the value that `claimK` gives for claim `j` mod 6 of inner proof `j` div 6. -/
def Fold.v (f : Fold T E) (j : Fin (6 * f.k)) : E :=
  (claimK f.MU f.M f.Cz f.ln (j / 6) (f.leaves (j / 6)) (j % 6)).2

/-- The function against which the fold's claims are tested: the extension Tab of the tables, as the sum over the system's
entries `key`. It depends on no list of records and has no term for message tables. -/
def Fold.g (f : Fold T E) : (Fin (f.MU + f.M + 6) → E) → E := entrySum f.MU f.M f.key

/-- The maps that read cells as a fold. `tag` is the tag of the fold's transcript, `systems` lists the fixed systems,
`opening` parses a first message, `pair` reads the two coefficients c0, c2 of a round message, `draw` turns a hash
value into a challenge, and `X` is an element of the field. `key` gives the key bytes that the words of a key's cell
name, `mu` gives the second part of a pair (kd, mu), and `dig` and `words` give a digest and a string of words as
64-bit words. -/
structure Reader (T : Sorts) (E : Type) where
  tag : T.Tag
  systems : List (Pinned T E)
  opening : T.Msg → Option (Opening T E)
  pair : T.Msg → E × E
  draw : T.Val → E
  X : E
  key : T.Ws → List Octet
  mu : T.Txt → List Octet
  dig : T.Dig → List (BitVec 64)
  words : T.Ws → List (BitVec 64)

/-- The start cell `st` opens the fold `f`. Its tag is the fold's tag, and the system of `f` is one of the listed systems.
Its message parses to the count 6 k, the key of that system and the claim data of `f`. -/
def Reader.Admits (F : Reader T E) (st : Start T) (f : Fold T E) : Prop :=
  st.tag = F.tag ∧ f.toPinned ∈ F.systems ∧
    F.opening st.msg = some ⟨6 * f.k, f.name, f.leaves⟩

/-- A fold that the start cell admits, or none if it admits no fold. The choice is unique when the listed systems have
distinct keys. -/
noncomputable def Reader.fold (F : Reader T E) (st : Start T) : Option (Fold T E) :=
  if h : ∃ f, F.Admits st f then some h.choose else none

/-- Reads each entry of a list as a pair: the key bytes that its words name, and its mu. -/
def Reader.pairs (F : Reader T E) (L : List (KDefine.Entry T)) : List Pair :=
  L.map fun x => (F.key x.1, F.mu x.2)

variable (F : Reader T E)

/-- The state of the fold's verifier after the last cell of a chain yields the challenge `e`; the list holds the values of
the earlier cells, latest first, and a missing value counts as the challenge 0. At the first cell, `e` is gamma, all
free coordinates remain, the point holds the constants at fixed coordinates and 0 elsewhere, and the claim is the
batch of the input values by gamma. A later cell sets the next free coordinate to `e` and updates the claim with the
message's two coefficients, and it changes nothing if no coordinate remains. -/
noncomputable def state (f : Fold T E) :
    Chain T → List (Option T.Val) → E → State (Fin (f.MU + f.M + 6)) E
  | .first _, _, e =>
    ⟨e, order f.MU f.M f.Cz, fill (zOf f.MU f.M f.Cz) bit fun _ => 0, batch e f.v⟩
  | .next ch _ m, vals, e =>
    let s := state f ch vals.tail ((vals.headD none).elim 0 F.draw)
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e, nextClaim s.claim (F.pair m).1 (F.pair m).2 e⟩

variable [Fintype E]

/-- Take the state after the last cell of the view yields the challenge `e`. The remaining rounds of the fold are `Doomed`
from that state, with `ClaimFold.line E 2` as the error of a round and truth tested against `f.g`. -/
def doomedAfter (f : Fold T E) (v : ViewK T) (e : E) : Prop :=
  let s := state F f v.chain v.vals e
  Doomed (line E 2) (ClaimFold.Holds f.g) (rounds f.S s.γ f.P s.todo s.Q s.claim)

/-- The count of bad challenges allowed in a round: 6 k - 1 for the draw of gamma, and 2 for each later round. -/
def roots (f : Fold T E) : Chain T → ℕ
  | .first _ => 6 * f.k - 1
  | .next _ _ _ => 2

/-- The maps on cells of `G`, extended by the fold: a start cell of an inner proof keeps the maps of `G`, and any other
start cell is read as a fold. A fold has room 0, points to no list, and has no tree shape and no cap. Its chain runs
exactly if `F.fold` picks a fold and the round number is at most that fold's count of free coordinates, and its round
error is `roots` of that fold over the size of the field, or 0 if `F.fold` picks none. -/
noncomputable def foldFrame (G : Game T) : Game T :=
  { G with
    room := fun st => if G.inner st then G.room st else 0
    msgPtrs := fun st => if G.inner st then G.msgPtrs st else []
    shape := fun st p => if G.inner st then G.shape st p else none
    caps := fun ch => if G.inner ch.start then G.caps ch else []
    runs := fun ch => if G.inner ch.start then G.runs ch else
      ∃ f ∈ F.fold ch.start, ch.round ≤ (order f.MU f.M f.Cz).length
    line := fun ch => if G.inner ch.start then G.line ch else
      (F.fold ch.start).elim 0 fun f => (roots f ch : ℚ) / Fintype.card E }

/-- The game `G` on the maps `foldFrame`, where chains of inner proofs keep the predicates of `G`, and `before`, `after`,
`ext`, `accepts` and `holds` fail at any other start cell that admits no fold. For the fold that `F.fold` picks,
`after` is `doomedAfter`, `before` says that a uniform challenge escapes `doomedAfter` with chance at most
`ClaimFold.line` at `roots`, and `ext` and `holds` say that all 6 k claims are true of `f.g`. A run is accepted if its
start cell admits some fold for which no coordinate remains and some value v is true of `f.g` at the final point and
gives the final claim when multiplied by `ClaimFold.weight` there. -/
noncomputable def foldGame (G : GameK T) : GameK T :=
  { G with
    frame := foldFrame F G.frame
    before := fun v => if G.frame.inner v.chain.start then G.before v else ∃ f ∈ F.fold v.chain.start,
      Pr (PMF.uniformOfFintype E) {e | ¬ doomedAfter F f v e} ≤ line E (roots f v.chain)
    after := fun v u => if G.frame.inner v.chain.start then G.after v u else
      ∃ f ∈ F.fold v.chain.start, doomedAfter F f v (F.draw u)
    ext := fun v => if G.frame.inner v.chain.start then G.ext v else
      ∃ f ∈ F.fold v.chain.start, ∀ j, ClaimFold.Holds f.g (f.P j, f.v j)
    accepts := fun r vals u => if G.frame.inner r.chain.start then G.accepts r vals u else
      ∃ f, F.Admits r.chain.start f ∧ let s := state F f r.chain vals (F.draw u)
        s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧
          ClaimFold.Holds f.g (s.Q, v)
    holds := fun st com l => if G.frame.inner st then G.holds st com l else
      ∃ f ∈ F.fold st, ∀ j, ClaimFold.Holds f.g (f.P j, f.v j) }

/-- The words of mu as a record holds them: the words from place 244 on of the record built from `mu` and an empty key
string. -/
def muWords (mu : List Octet) : List (BitVec 64) := (rowWords [] mu).drop 244

/-- Two conditions on how the cell of a list of pairs (kd, mu) is read. Each mu has 64 bytes, and the code of lists is
injective on lists of at most `W` items. -/
def Reader.Coded (G : GameK T) (W : ℕ) : Prop :=
  (∀ t, (F.mu t).length = 64) ∧
  ∀ ρ ρ' : List T.Txt, ρ.length ≤ W → ρ'.length ≤ W → G.frame.code ρ = G.frame.code ρ' → ρ = ρ'

/-- The conditions on a reader. `uniform` says that a draw takes each field element with chance 1 over the size of the
field, `coded` is `Coded`, and `keys` says that listed systems with equal keys are equal. `systems` says that each
listed system is `Tested`, that 6 k - 1 over the size of the field is at most `N.κ`, that its `Cz` + 24 rounds are at
most `N.R`, and that 2^`ln` - 16 is at most `W`. -/
structure Reader.Ok [Fintype T.Val] (G : GameK T) (N : Nums) (W : ℕ) : Prop where
  uniform : ∀ e, chance {u | F.draw u = e} = 1 / Fintype.card E
  coded : F.Coded G W
  keys : ∀ s ∈ F.systems, ∀ s' ∈ F.systems, s.name = s'.name → s = s'
  systems : ∀ s ∈ F.systems, Tested s ∧ ((6 * s.k - 1 : ℕ) : ℚ) / Fintype.card E ≤ N.κ ∧
    s.Cz + 24 ≤ N.R ∧ 2 ^ s.ln - 16 ≤ W

/-- Every start cell of an inner proof has room at most `W`. The condition covers all such cells, whether or not their
chains run. -/
def Rooms (G : GameK T) (W : ℕ) : Prop := ∀ st, G.frame.inner st → G.frame.room st ≤ W

/-- The bad event on a database `D`. Either `D` holds a clash (two cells of one label with one digest), or the extended
game accepts a run on a false input. For an inner proof this means that `G.holds` fails, and for a fold that the start
cell admits a fold with a claim that is false of `f.g`. -/
def Miss (G : GameK T) (D : DB (Cell T) T.Val) : Prop :=
  G.system.ST D ∨ ∃ r, (foldGame F G).Accepted D r ∧
    if G.frame.inner r.chain.start then ¬ G.holds r.chain.start r.com r.named else
      ∃ f, F.Admits r.chain.start f ∧ ∃ j, ¬ ClaimFold.Holds f.g (f.P j, f.v j)

/-- The bounds hold for every oracle program `P` within the caps `q`, `d`, `n`, every initial state of mass 1, and every
assignment `luck` of errors to calls that meets `Charges` for the extended game. For all positive `a` and `e`, the
chance of `Miss` and the measured chance that the extractor fails are each at most the square of `yK`, taken at the
total error `P.lucky` charged to the calls. If `q` = 0, the chance of `Miss` is at most that total error plus (`N.β` +
1) n^2 `N.r2` / 2. -/
def Bounds [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (G : GameK T) (N : Nums) (W : ℕ) : Prop :=
  ∀ (Mem : Type) [Fintype Mem] (slots : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val Mem slots) (ψ : Reg (Cell T) T.Val Mem slots → ℂ) (q d n : ℕ),
    KDefine.Charges (foldGame F G) luck → P.Caps q d n → mass ψ = 1 →
    (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ (Miss F G) ≤ yK N W q d n (P.lucky ψ luck) a e ^ 2 ∧
      Chains.measured P ψ (fun _ D => (foldGame F G).ExtFails D) ≤ yK N W q d n (P.lucky ψ luck) a e ^ 2) ∧
    (q = 0 → P.prob ψ (Miss F G) ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2)

/-- The game `G` with its frame replaced by `FoldGame.noLeaves G.frame`, in which no transcript starts an inner proof. All
other fields are those of `G`. So `foldGame` reads every transcript of this game as a fold. -/
def noLeaves (G : GameK T) : GameK T := { G with frame := FoldGame.noLeaves G.frame }

/-- Let `E` be a finite field of characteristic 2. Assume that `G` meets the round rules `RulesK`, that every inner proof
has room at most `W`, and that the reader meets `Reader.Ok`. Then the game extended by the fold meets `RulesK` with
the same numbers. No hypothesis concerns the doom that `foldGame` defines for a fold. -/
def FoldRulesStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (E : Type) [Field E] [Fintype E] [CharP E 2] (G : GameK T)
    (F : Reader T E) (N : Nums) (W : ℕ), RulesK G N W → Rooms G W → F.Ok G N W → RulesK (foldGame F G) N W

/-- Let `E` be a finite field of characteristic 2. Assume that `G` meets `RulesK`, that every inner proof has room at most
`W`, that the reader meets `Reader.Ok`, and that `N` and `W` meet `Circuit.Unregistered.KDefine.Ok`. Then `Bounds`
holds, which covers inner proofs and folds together. -/
def FoldDefineStmt : Prop :=
  ∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (E : Type) [Field E]
    [Fintype E] [CharP E 2] (G : GameK T) (F : Reader T E) (N : Nums) (W : ℕ),
    RulesK G N W → Rooms G W → F.Ok G N W → KDefine.Ok N W → Bounds F G N W

/-- Concrete values for the upper bounds in `Nums`. They are 2^-218 for the error of a round, 2^-507 for the chance that a
value meets a given chaining value, and 2^-448 for the chance that it meets a given digest. The caps on counts are 160
digests in one input, 60,117,792 positions in trees and 905 rounds. -/
def caps : Nums := ⟨1 / 2 ^ 218, 1 / 2 ^ 507, 1 / 2 ^ 448, 160, 60117792, 905⟩

end Aggregate.Iop.FoldGame.Any
