import Aggregate.Circuit.Statement.Fidelity.PathMeaning
import Aggregate.Circuit.Statement.Fidelity.Walk
import Aggregate.Inner.Statement.GameBase
import Aggregate.Inner.Statement.Tables
/-! # What the circuit's rows for one inner proof force, on words

This module states, on words, what a run of the inner verifier is, on the transcript machine of section 2 of specs/aggregate-proof-system.md and for any model
`X` in place of the permutation p12. It defines the data of a size class, the
record of a run, the words that the transcript absorbs before the cap of the slot oracle O1, the sizes of the trees,
and how an opened row climbs to its entry of a cap. The predicate `Forces` bounds the count `s`, fixes the lengths of
these words, takes the key table's cap from `com`, and requires each opened row to climb to its cap. It then says
that, for every message list whose table takes the value `Mv` at the point that the run records and for all trees that
hold these caps and rows, the verifier runs to the recorded last machine, and its output claims hold if the five
recorded claims on fixed tables hold on the entries `key`. This stands for item 3 of the outer relation in section 8 of specs/moraine-two-layer.md. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Ran

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

/-- The number below 2^64 whose word is `k`, or 0 if there is none. It inverts `Fields.word`. -/
noncomputable def num (k : K) : ℕ := if h : ∃ w < 2 ^ 64, k = Fields.word w then h.choose else 0

/-- The element of E_4 whose limbs are `v 0` to `v 3`, lowest first. Limb `p` is the coefficient of `Fields.Y ^ p`. -/
noncomputable def e4 (v : Fin 4 → K) : E4 := ∑ p : Fin 4, algebraMap K E4 (v p) * Y ^ (p : ℕ)

/-- The digests of tree `i`'s cap in index order, cut as runs of seven words from `w`. For tree 0, the key table's tree,
`w` is already in index order. For any other tree, `Paths.capOrder` undoes the order in which the inner proof sends
its cap. -/
def entries (i : ℕ) (w : List K) : List (List K) :=
  let sent := (List.range (w.length / 7)).map fun e => (w.drop (7 * e)).take 7
  if i = 0 then sent else capOrder sent

/-- The data of one size class of inner proof. `pins` and `tabs` hold its parameters and tables, `ids₁` the sent columns
of `O1`, `tag` the transcript's tag, and `before` the constant words absorbed before `com`. `pad` counts the zero
words after the message digest, `clear` the digest words and `spare` the words after them; `treeTag` is the tag of
trees, `regLeaf` and `regNode` are the domains of the key table's rows and nodes, and `leaf` and `node` those of the
inner proof's rows and nodes. -/
structure Class where
  pins : Pins
  tabs : Tables.Tabs
  ids₁ : Finset ℕ
  tag : ℕ
  before : List ℕ
  (pad clear spare treeTag regLeaf regNode leaf node : ℕ)

/-- What a run holds beside the statement. `s` is the count of used slots, the spare ones included, `clear` the digest
words, `spare` the words after them, and `cap i` the words of tree `i`'s cap. `last` is the machine at the end,
`opened` the opened rows, and `left` the points and values of the claims that the verifier leaves. -/
structure Run where
  s : ℕ
  (clear spare : List K)
  cap : ℕ → List K
  last : Mach K
  opened : List (Opening K)
  left : InnerClaims E4

namespace Class
variable (c : Class)

/-- The set offsets of the bitmap `bm`: the offsets `i` below 2^n whose bit `i mod 64` of word `i / 64` is set. -/
noncomputable def indices (bm : List K) : Finset ℕ :=
  (range (2 ^ c.pins.n)).filter fun i => (num (bm.getD (i / 64) 0)).testBit (i % 64)

/-- The `Head` of the class for the bitmap `bm`, the count `s` of used slots and the digest words `clear`. It keeps `pins`
and `ids₁`, and applies `c.tabs.rm` to `Fields.β`, the set offsets of `bm` and `s`. Word `x` of spare slot `k`'s plane
block is the digest word at position `clearAt k x`, or zero if `clearAt` gives none or the position lies past the end
of `clear`. -/
noncomputable def head (clearAt : ℕ → ℕ → Option ℕ) (bm : List K) (s : ℕ) (clear : List K) : Head :=
  ⟨c.pins, c.tabs.rm β (c.indices bm) s, c.ids₁,
    fun k x => (clearAt k x).elim 0 fun a => BitVec.ofNat 64 (num (clear.getD a 0))⟩

/-- Message 0 of the transcript, up to the cap of `O1`. It is the constant words `before`, then `com`, the bitmap, `s`,
the message digest `dg`, `pad` zero words, the digest words and the words after them. -/
noncomputable def first (com bm dg : List K) (t : Run) : List K :=
  c.before.map Fields.word ++ com ++ bm ++ [Fields.word t.s] ++ dg ++ List.replicate c.pad 0 ++
    t.clear ++ t.spare

/-- The domains of the rows and nodes of tree `i`. Tree 0 is the key table's tree and takes `regLeaf` and `regNode`; every
other tree takes `leaf` and `node`. -/
def doms (i : ℕ) : ℕ × ℕ := if i = 0 then (c.regLeaf, c.regNode) else (c.leaf, c.node)

end Class

variable {R : Type} [Field R] [Algebra K R] (X : Model K R)

/-- The transcript machine that starts under `salt` and `tag`, absorbs the words `w`, and then reads `cap` as a list of
digests of seven words each. -/
noncomputable def started (salt : ℕ → K) (tag : K) (w cap : List K) : Mach K :=
  ((Mach.init X salt tag).absorbAll X w).digests X (cap.length / 7) cap

/-- The opening `o` is valid for a tree `tr`, given by the base-2 logarithm of its count of cap digests, its steps from
the cap down and its row length. The cap has 7 * 2^`tr.1` words, the row has `tr.2.2` words, and the row at position
`o.x` climbs with its siblings to its entry of the cap. Hashing uses `X`, `salt`, the class's tree tag and the domains
of tree `o.tree`. -/
def Opens (c : Class) (salt : ℕ → K) (tr : ℕ × List ℕ × ℕ) (cap : List K) (o : Opening K) :
    Prop :=
  cap.length = 7 * 2 ^ tr.1 ∧ o.row.length = tr.2.2 ∧
    Paths.Opens X salt (Fields.word c.treeTag) (c.doms o.tree).1 (c.doms o.tree).2 tr.2.1.reverse
      (entries o.tree cap) o.x o.row o.kids

/-- The trees that the inner verifier opens for `Z`, in order and without their labels. Each is given by the base-2
logarithm of its count of cap digests, its steps and its row length. -/
noncomputable def sizes (Z : Statement) : List (ℕ × List ℕ × ℕ) :=
  let T : Oracle.Sorts := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
  (trees (T := T) ⟨fun _ => (), fun _ => (), (), ()⟩ Z).map fun t => (t.capLog, t.steps, t.rowLen)

/-- The run `t` is well formed: `t.s` is below 2^(nu + 1) for nu = `c.pins.n`, `com` is one word followed by the cap of
tree 0, and the bitmap `bm`, the message digest `dg`, the digest words, the words after them and the caps of trees 0
and 1 have the lengths of the size class. Each opened row names a tree in `sizes`, the row and that tree's cap have
the lengths given there, and the row climbs under `salt` to its entry of the cap. Take any message list `ρ` whose
message table has the value `t.left.Mv` at the point (`t.left.zo`, `t.left.zc`), and any trees with the caps of `t`
that hold the opened rows; `ρ` is not tied to `dg` here. Then the inner verifier `innerQ` runs along the steps `ss` to
the state `t.last` with some output claims, from the transcript that starts under `salt` with the tag `c.tag` and
absorbs `c.first com bm dg t` and the cap of tree 1. If the first five claims of `t.left`, placed in the stack of
tables, hold for the extension of the entries `key`, then every output claim holds on the data for `ρ`. -/
def Forces (c : Class) (clearAt : ℕ → ℕ → Option ℕ) (ss : List (Step K)) (MU M Cz : ℕ)
    (key : List (Entry E4)) (salt : ℕ → K) (com bm dg : List K) (t : Run) : Prop :=
  let h := c.head clearAt bm t.s t.clear
  t.s < 2 ^ (c.pins.n + 1) ∧ bm.length = 2 ^ c.pins.n / 64 ∧ dg.length = 7 ∧
  com.length = 1 + 7 * 2 ^ c.pins.capLog ∧ t.cap 0 = com.drop 1 ∧ t.clear.length = c.clear ∧
  t.spare.length = c.spare ∧ (∃ tr ∈ (sizes (h.on [] 0))[1]?, (t.cap 1).length = 7 * 2 ^ tr.1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (sizes (h.on [] 0))[o.tree]?, Opens X c salt tr (t.cap o.tree) o) ∧
  let m := started X salt (Fields.word c.tag) (c.first com bm dg t) (t.cap 1)
    ∀ (ρ : MsgList) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row),
      MM c.pins.n (MessageClaim.word ρ) t.left.zo t.left.zc = t.left.Mv → e.cap = t.cap →
      (∀ o ∈ t.opened, e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0) →
      ∃ out, RunsQ X e (innerQ wd e4 (h.on ρ 0)) ss m out t.last ∧
        ((∀ i < 5, ClaimFold.Holds (entrySum MU M key) (claim MU M Cz c.pins.n 0 t.left i)) →
          ∀ x ∈ out, x.Holds (h.on ρ 0).data)

end Aggregate.Iop.Fidelity.Ran
