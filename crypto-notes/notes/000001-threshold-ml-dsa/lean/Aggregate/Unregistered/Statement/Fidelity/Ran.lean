import Aggregate.Circuit.Statement.Fidelity.Runs
import Aggregate.Unregistered.Statement.Games.Inner
/-! # A run of the inner verifier for unregistered keys, on words

This module says, on words, what it means that the inner verifier of the form for unregistered keys accepts. It
defines the constants of a size class, the data of a run, the opening of a row to its tree's cap, and the statement
`Forces`. A run takes place on the transcript machine of the inner hash (section 2 of specs/aggregate-proof-system.md), over any model `X` in the place of
`p12`. The module contains no rows of the circuit. It corresponds
to sections 5 and 6 of specs/unregistered-keys.md. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.Inner

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Ran.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.InnerGame.Any (Head trees)
open Aggregate.Iop.FoldGame.Any (Pair rowsOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

/-- The constants of a size class: `pins` holds its parameters, `tabs` its fixed tables, `ids₁` the numbers of the columns
of the slot oracle O1, `tag` the transcript's tag and `before` the constant words absorbed before `com`. The counts
`pad`, `clear` and `spare` give the zero words after the list's digest, the digest words and the proof words that
follow them. Trees hash under `treeTag`, with the domains `regLeaf` and `regNode` for rows and nodes of the pair table
and `inner` and `node` for those of the other trees. -/
structure Class where
  pins : Pins
  tabs : Any.Pin.Tabs
  ids₁ : Finset ℕ
  tag : ℕ
  before : List ℕ
  (pad clear spare treeTag regLeaf regNode inner node : ℕ)

/-- What a run holds beside the statement. `clear` holds the digest words, `spare` the proof words absorbed after them,
`cap i` the words of the cap of tree `i`, and `last` the state of the machine at the end. `opened` lists the opened
rows with their paths, and `left` holds the claims, the point and the value that the verifier leaves. -/
structure Run where
  (clear spare : List K)
  cap : ℕ → List K
  last : Mach K
  opened : List (Opening K)
  left : Circuit.Unregistered.Gm.InnerK E4

namespace Class
variable (c : Class)

/-- The public data of the inner verifier for the class `c`, the count `s` of used slots and the digest words `clear`.
`clearAt k x` gives the place among the digest words of word `x` of the plane block of spare slot `k`. That word reads
as zero if it has no place or if its place lies past the end of `clear`. -/
noncomputable def head (clearAt : ℕ → ℕ → Option ℕ) (s : ℕ) (clear : List K) : Head :=
  ⟨c.pins, c.tabs.rm β s, c.ids₁,
    fun k x => (clearAt k x).elim 0 fun a => BitVec.ofNat 64 (num (clear.getD a 0))⟩

/-- The words that the transcript absorbs before the cap of the slot oracle O1. They are the constant words `before`, then
`com`, the word `s`, the list's digest `dg`, `pad` zeros, the digest words and the proof words `spare` of the run.
This is the start in section 5 of specs/unregistered-keys.md. -/
noncomputable def first (com : List K) (s : K) (dg : List K) (t : Run) : List K :=
  c.before.map word ++ com ++ [s] ++ dg ++ List.replicate c.pad 0 ++ t.clear ++ t.spare

/-- The domains of the inner hash for the rows and for the nodes of tree `i`. Tree 0, the pair table, takes `regLeaf` and
`regNode`, and every other tree takes `inner` and `node`. -/
def doms (i : ℕ) : ℕ × ℕ := if i = 0 then (c.regLeaf, c.regNode) else (c.inner, c.node)

end Class

variable {R : Type} [Field R] [Algebra K R] (X : Model K R)

/-- The opening `o` is valid for the tree shape `tr`, which gives the logarithm of the count of digests in the cap, the
steps from the cap down and the length of a row. The cap has `7 * 2 ^ tr.1` words, and the row has the tree's length.
The row at position `o.x` climbs along `o.kids` to its entry of the cap, hashed under `salt`, the tag `treeTag` and
the domains of tree `o.tree`. -/
def Opens (c : Class) (salt : ℕ → K) (tr : ℕ × List ℕ × ℕ) (cap : List K) (o : Opening K) : Prop :=
  cap.length = 7 * 2 ^ tr.1 ∧ o.row.length = tr.2.2 ∧
    Paths.Opens X salt (word c.treeTag) (c.doms o.tree).1 (c.doms o.tree).2 tr.2.1.reverse
      (entries o.tree cap) o.x o.row o.kids

/-- The shapes of the trees that `trees` lists for `Z`, without their labels. Each shape is the logarithm of the count of
digests in the cap, the steps and the length of a row. -/
noncomputable def sizes (Z : Any.Digested) : List (ℕ × List ℕ × ℕ) :=
  let T : Oracle.Sorts := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
  (trees (T := T) ⟨fun _ => (), fun _ => (), (), ()⟩ Z).map fun t => (t.capLog, t.steps, t.rowLen)

/-- The run `t` is a run of the inner verifier on `com`, the word `cnt` that holds s, the list's digest `dg` and the
digest words. On shapes, s is below 2^(nu + 1) for nu = `c.pins.n`, `dg` has seven words, `com` is one word and then
the cap of tree 0, and `t.clear`, `t.spare` and the cap of tree 1 have their lengths. Each opened row climbs to its
tree's cap, under the salt `ts` in tree 0 and under `salt` elsewhere, and the point (`cs`, `cw`) for the record table
holds u^(2^i) at `cw i` for i < 13 and u^(2^(13 + i)) at `cs i` for i < nu, where u is `cw 0`. Take any list `ρ` of 1
to 2^nu - 16 records with s = 16 + its length, whose record table has the value `Pv` at that point, and any trees with
the caps `t.cap` that hold the opened rows; then the machine, started under `salt` on `c.first` and the cap of tree 1,
runs `innerQ` along the steps `ss` to an output `out` and the state `t.last`. If the six claims `claimK` of `t.left`
hold on the extension given by the table entries `key`, then every claim in `out` holds on the data for `ρ`. -/
def Forces (c : Class) (clearAt : ℕ → ℕ → Option ℕ) (ss : List (Step K)) (MU M Cz : ℕ)
    (key : List (Entry E4)) (salt ts : ℕ → K) (com : List K) (cnt : K) (dg : List K) (t : Run) : Prop :=
  let h := c.head clearAt (num cnt) t.clear
  num cnt < 2 ^ (c.pins.n + 1) ∧ dg.length = 7 ∧
  com.length = 1 + 7 * 2 ^ c.pins.capLog ∧ t.cap 0 = com.drop 1 ∧ t.clear.length = c.clear ∧
  t.spare.length = c.spare ∧ (∃ tr ∈ (sizes h.blank)[1]?, (t.cap 1).length = 7 * 2 ^ tr.1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (sizes h.blank)[o.tree]?, Opens X c (if o.tree = 0 then ts else salt) tr (t.cap o.tree) o) ∧
  (∀ i < 13, t.left.cw i = t.left.cw 0 ^ 2 ^ i) ∧ (∀ i < c.pins.n, t.left.cs i = t.left.cw 0 ^ 2 ^ (13 + i)) ∧
  let m := started X salt (word c.tag) (c.first com cnt dg t) (t.cap 1)
    ∀ (ρ : List Pair) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row),
      1 ≤ ρ.length → ρ.length ≤ 2 ^ c.pins.n - 16 → num cnt = 16 + ρ.length →
      Circuit.Unregistered.pt (algebraMap K E4 Circuit.xK) c.pins.n (rowsOf ρ) t.left.cs t.left.cw = t.left.Pv → e.cap = t.cap →
      (∀ o ∈ t.opened, e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0) →
      ∃ out, RunsQ X e (InnerGame.Any.innerQ wd e4 (h.on ρ 0 0)) ss m out t.last ∧
        ((∀ i < 6, ClaimFold.Holds (entrySum MU M key) (claimK MU M Cz c.pins.n 0 t.left i)) →
          ∀ x ∈ out, x.Holds (h.on ρ 0 0).data)

end Aggregate.Iop.Fidelity.Ran.Any
