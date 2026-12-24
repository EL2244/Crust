import Aggregate.Inner.Statement.GameBase
import Aggregate.Inner.Statement.OneMessageWalk
/-! # Inner proofs that serve one message, in the extraction game

This module places inner proofs in a game on the inputs and values of the inner hash, for the case where all signers
sign one message M'. The reader takes M' from the start of the
transcript, no message list is read, and the rows below s hold words(M'). The module defines the statement `wide`, the
interface `Reader` with its conditions `Reader.Ok`, the resulting `reading`, and the game `innerGame`. It then states
two results, each under its own hypotheses: the tree of the check `innerQ` is `Doomed` when the inner proof's tree
is, with a converse under two surjectivity hypotheses; and the game meets `Rules`.
The check `innerQ`, the trees and the numbers `nums` come unchanged from
the general case (sections 4 to 10 of specs/aggregate-inner-proof.md). -/
open Aggregate.Iop.MessageClaim

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.OneMessageInner

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

/-- This is the inner statement for the one message `m` and the key table rows `R`, where `h` supplies `pins`, `M`,
`ids₁`, the bitmap `h.M.bm` and the digest words `h.clear`. Every offset gets the message `m`. Entry `i` of row `j` of
the message table is `MessageClaim.sw m i`, word `i` of words(m), if `j < h.M.s`, and zero otherwise. -/
def wide (h : Head) (m : List Octet) (R : ℕ → ℕ → ℕ → ℕ → ℤ) : Statement :=
  ⟨h.pins, h.M, h.ids₁, ⟨R, h.M.bm, fun _ => m, h.clear⟩,
    fun j i => if j < h.M.s then sw m i else 0⟩

/-- For a start of an inner proof, `head` gives its `Head` data if it has any, `msg` gives the one message whose 27 words
it absorbs, and `q` gives its verifier as a `FlatQ`. `labels` names the trees, `items` reads the items of a transcript
message, `stream` reads a hash value as drawn values, and `caps` gives the cap digests that a message holds. `wd r i`
is word `i` of the hash input `r`, `e4` maps four words to an element of `E4`, `fill` is a filler input, and `zero` is
a fixed digest that `reading` returns for `dg`. -/
structure Reader (T : Sorts) (U Y : Type) where
  head : Start T → Option Head
  msg : Start T → List Octet
  labels : Labels T
  q : Start T → FlatQ U Y T.Ws (List (Leaving E4))
  items : T.Msg → ℕ → U
  stream : T.Val → Y
  caps : Start T → ℕ → T.Msg → List T.Dig
  wd : T.Ws → ℕ → K
  e4 : (Fin 4 → K) → E4
  fill : T.Ws
  zero : T.Dig

variable {T : Sorts} {U Y : Type} (L : Reader T U Y)

/-- A start is admitted exactly when `L.head` gives it some `h`; otherwise it has no rounds and no trees, and `good`,
`derived`, `found` and `holds` are true of it. Here `weight` and `room` are zero, `dg` is `L.zero`, `hw` is 7, no
field reads a message list, rounds and trees are those of `wide h [] 0`, `good` asks that each output claim holds on
the data of `wide h [] 0`, and `derived` says that `c₀` is the committed rows (`IsC0`) of some key table. For every
key table `R` whose committed rows under `wide h (L.msg st) R` are `c₀`, `found` asks that the list of candidate
witnesses from `c₁` holds a table with `Good` slots, and `holds` asks that some table `On` `h.pins.g₀` and `h.ids₁`
has `Good` slots. -/
noncomputable def reading : Reading T U Y (List (Leaving E4)) where
  admits st := L.head st ≠ none
  weight _ := 0
  room _ := 0
  rounds st := (L.head st).elim 0 fun h => innerRounds (wide h [] 0)
  dg _ := L.zero
  trees st := (L.head st).elim [] fun h => trees L.labels (wide h [] 0)
  q st _ := L.q st
  items := L.items
  stream := L.stream
  caps := L.caps
  good st out := ∀ h ∈ L.head st, ∀ c ∈ out, c.Holds (wide h [] 0).data
  derived st c₀ := ∀ h ∈ L.head st, ∃ R, IsC0 L.wd (wide h [] R) c₀
  found st c₀ c₁ _ := ∀ h ∈ L.head st, ∀ R, let Z := wide h (L.msg st) R
    IsC0 L.wd Z c₀ → ∃ a ∈ Z.list fun x => column L.wd h.ids₁ (c₁ x), Z.l.Good (Z.slotsOf a)
  holds st c₀ _ := ∀ h ∈ L.head st, ∀ R, let Z := wide h (L.msg st) R
    IsC0 L.wd Z c₀ → ∃ a, On h.pins.g₀ h.ids₁ a ∧ Z.l.Good (Z.slotsOf a)
  fill := L.fill
  hw := 7

/-- This game keeps the values and nodes of the given game `G` and reads its inner proofs by `reading L`. It applies
`OneMessageWalk.game` to `reading L`, the constant `nums.κ` and `G`. -/
noncomputable def innerGame (G : Game T) : Game T := OneMessageWalk.game (reading L) nums.κ G

/-- The conditions on the reader `L` in the game `G`: the four kinds of tree labels (`regLeaf n` and `regNode n` for key
tables, `leaf` and `node` for the other trees) all differ from `G.msgLab`, the label of message lists. For each start
`st` with head `h`, the statement `wide h [] 0` is `Pinned`, and for all key rows `R` the statement `Z` on `L.msg st`
and `R` meets `h.M.Means Z.l h.pins.t` whenever it is `Counted`. Also `L.q st` is `Fair`, and its protocol equals
`innerQ` on the statement with the message `L.msg st` and zero in place of the key rows. -/
def Reader.Ok [Inhabited T.Ws] [Fintype Y] [Nonempty Y] (G : Game T) : Prop :=
  (∀ n, L.labels.regLeaf n ≠ G.msgLab ∧ L.labels.regNode n ≠ G.msgLab) ∧
  L.labels.leaf ≠ G.msgLab ∧ L.labels.node ≠ G.msgLab ∧
  ∀ st, ∀ h ∈ L.head st, Pinned (wide h [] 0) ∧
    (∀ R, let Z := wide h (L.msg st) R; Z.Counted → h.M.Means Z.l h.pins.t) ∧
    (L.q st).Fair ∧ (L.q st).iop = innerQ L.wd L.e4 (wide h (L.msg st) 0)

/-- Assume that the statement `wide h m R` is `Pinned` and that `ws 0` holds the rows of the key table of `R`, in the
sense of `IsC0`. Let `p` be the tree of rounds of that statement on the columns `h.ids₁` read from the rows `ws 1`,
and let `p'` be the tree of the check `innerQ` on the rows `ws`, where `innerQ` gets the message `m` and zero in place
of `R`. For every bound `κ` and every predicate `good` on the claims that leave, `p'` is `Doomed` if `p` is. The
converse holds if every string of 128 words occurs as the first 128 words of some row under `wd` and `e4` is
surjective. -/
def WideTreeStmt : Prop :=
  ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (h : Head)
    (m : List Octet) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (ws : ℕ → ℕ → Row) (κ : ENNReal)
    (good : List (Leaving E4) → Prop), Pinned (wide h m R) → IsC0 wd (wide h m R) (ws 0) →
    let p := (wide h m R).parts.tree fun x => column wd h.ids₁ (ws 1 x)
    let p' := (innerQ wd e4 (wide h m 0)).tree ws
    (Doomed κ good p → Doomed κ good p') ∧
    ((∀ f : ℕ → K, ∃ r, ∀ i < 128, wd r i = f i) → Function.Surjective e4 →
      Doomed κ good p' → Doomed κ good p)

/-- The game `innerGame L G` meets `Rules` at the numbers `nums`. This holds for every reader `L` and game `G` under two
hypotheses: `G` is `Uniform` for the map `L.stream` at `nums`, and `L.Ok G` holds. -/
def WideInnerRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y : Type) [Inhabited T.Ws] [Fintype T.Val] [Fintype Y] [Nonempty Y]
    (L : Reader T U Y) (G : Game T), Uniform G L.stream nums → L.Ok G → Rules (innerGame L G) nums

end Aggregate.Iop.OneMessageInner
