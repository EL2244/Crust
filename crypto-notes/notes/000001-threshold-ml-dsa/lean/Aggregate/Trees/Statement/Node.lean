import Aggregate.Circuit.Statement.Fidelity.OneMessage
import Aggregate.Circuit.Statement.Fidelity.OneMessagePinned
import Aggregate.Circuit.Statement.Fidelity.StackMeaning
import Aggregate.Trees.Statement.Core
import Aggregate.Trees.Statement.Rows
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Tree.Rec

/-!
# The circuits of the tree give nodes of the descent

`Aggregate.Descent` states the tree game on nodes with tuples, and leaves the other tests free. Here the nodes are read
from words, and the tests are listings of the verifiers under the inner hash: the inner verifier with its path to the root of
the key list, the verifier of middle proofs and the fold of claims. The claims say that words which meet the matrices of
a wrap, of a join or of an outer circuit give a node that passes. They take tests on the term lists, which a program
runs and the kernel checks on modules that run/aggregate-kernel-tree.sh generates. The inner hash is the fixed permutation that the circuits evaluate, and no claim here
speaks of its security. No theorem shows a node that passes, or a win of the game.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fidelity.Tie (read mats addrOf Cert)
open Aggregate.Iop.Fields (K E4)

/-! ## Nodes -/

/-- A claim on the value of a middle system's tables at a point. -/
abbrev Evaluation := (Fin 45 → E4) × E4
/-- An inner proof as a wrap holds it: the size class, the commitment of its shard, its bitmap, the nodes of its path, the verifier's run,
and the transcript of the wrap's fold. -/
structure InnerRun where
  size : Size
  (com bitmap : List K)
  path : List (List K)
  run : Ran.Run
  fold : Mach K
/-- A middle proof as its parent holds it: the words of its statement, the verifier's run, and the transcript of the
parent's fold. -/
structure MiddleRun where
  words : List K
  run : Core.Run
  fold : Mach K
/-- Words as numbers. -/
def numbers (l : List K) (i : ℕ) : ℕ := Ran.num (l.getD i 0)
/-- The five claims that an inner verifier leaves. -/
def InnerRun.claims (y : InnerRun) : List Evaluation := (List.range 5).map (MessageClaim.claim 20 19 19 y.size.ln 0 y.run.left)

variable (tables : Size → List (ClaimFold.Entry E4))
/-- Public values and claims carry their size class, and `tables` gives the entries of each middle system. A block is the
number of a shard. -/
def parts : Parts ℕ where
  Pub := Size × List ℕ
  Block := Size × ℕ
  Inner := InnerRun
  Proof := MiddleRun
  Claim := Size × Evaluation
  Dig := DigestSum
  tuple u y := ⟨(setAt (numbers y.bitmap) 0 (2 ^ u.1.ln / 64)).image (u.2 * 2 ^ u.1.ln + ·), y.run.s - 16, 1,
    sumOf (numbers y.run.clear)⟩
  capS := 6048
  capI := 64
  holds e := ClaimFold.Holds (entrySum 20 19 (tables e.1)) e.2
  innerTrue y := ∀ e ∈ y.claims, ClaimFold.Holds (entrySum 20 19 (tables y.size)) e
/-- The accumulated claim in a statement. -/
def accOf (w : ℕ → ℕ) : Evaluation :=
  let el (i : ℕ) := Fold.el limbs embAlg ((List.range 4).map fun l => word (w (32 + 4 * i + l)))
  (fun k => el (45 - 1 - k), el 45)
/-- A middle statement. The levels 65, 67 and so on count as 1, 2 and so on. -/
def middleOf (c : Size) (w : ℕ → ℕ) : (parts tables).Middle := ⟨(w 1 - 63) / 2, (c, publicAt c w 2), tupleAt c w, (c, accOf w)⟩

/-! ## The tests -/
section
variable (pub : Size × List ℕ)
/-- The salt among the public values. -/
def saltIn (l : ℕ) : K := word (pub.2.getD (14 + l) 0)
/-- The fold under the level `lv`, keyed by `own` and the middle system's key, takes the claims `cs` to `out`. -/
def Folds (lv : ℕ) (own : List K) (cs : List Evaluation) (out : Size × Evaluation) (m : Mach K) : Prop :=
  out.1 = pub.1 ∧ Core.Folded limbs embAlg (saltIn pub) (word lv) (own ++ (pub.2.take 7).map word)
    (fun j : Fin cs.length => cs[j].1) (fun j => cs[j].2) out.2 m
/-- The transcript has a round, messages and hashed inputs keep the limits of the hash, and each round has a call. -/
def Short (last : Mach K) (opened : List (Paths.Opening K)) : Prop := last.ended ≠ [] ∧
  (∀ r ∈ last.ended, r.length < 2 ^ 16 ∧ ∀ b ∈ r, b.length ≤ 16) ∧ (∀ o ∈ opened, ∀ w ∈ o.row :: o.kids, w.length < 2 ^ 24) ∧
  ∀ r ∈ last.ended, r ≠ []
/-- The descriptor of the shard climbs to the root along the bits of `u`, and the inner verifier accepts on each message whose 27 words the public values hold. -/
def InnerRan (u : ℕ) (y : InnerRun) : Prop := let c := pub.1
  ∃ x ∈ PinsTie.classes, x.c.n = c.ln ∧ let k := OneMessagePinned.kind { x with c := c.inner }
    17 ≤ y.run.s ∧ u < 2 ^ c.height ∧ Short y.run.last y.run.opened ∧
    Climbs limbs (saltIn pub) (fun i => word (pub.2.getD (7 + i) 0))
      (hashK limbs (saltIn pub) 0x1d (k.pre.map word ++ y.com))
      ((List.range c.height).map fun e => if u.testBit e then 1 else 0) y.path ∧
    ∀ m, (pub.2.drop 21).map word = OneMessage.words m →
      Forces limbs k.cls k.clearAt k.steps 20 19 19 (tables c) (saltIn pub) m y.com y.bitmap y.run
end
/-- The words of a child give its statement, and the verifier of middle proofs accepts them and leaves the fresh claim. -/
def Checked (y : (parts tables).Middle × MiddleRun × Size × Evaluation) : Prop := let c := y.1.pub.1
  y.1 = middleOf tables c (numbers y.2.1.words) ∧ y.2.1.words.length = c.kind.len ∧ IsLevel (numbers y.2.1.words 1) ∧
    y.2.2.1 = c ∧ Core.CoreRan limbs embAlg (Core.pinned c) (saltIn y.1.pub) y.2.1.words (List.ofFn y.2.2.2.1) y.2.2.2.2
      y.2.1.run
/-- The tests of each kind of node. The first child carries the transcript of the fold. -/
def tests : (parts tables).Node → Prop
  | .wrap x u y => x.pub.1 ∈ sizes ∧ u.1 = x.pub.1 ∧ y.size = x.pub.1 ∧ InnerRan tables x.pub u.2 y ∧ Folds x.pub 65 [] y.claims x.acc y.fold
  | .join x y z _ => x.pub.1 ∈ sizes ∧ Checked tables y ∧ Checked tables z ∧ x.level ≤ 32 ∧
      Folds x.pub (2 * x.level + 63) [] [y.1.acc.2, y.2.2.2, z.1.acc.2, z.2.2.2] x.acc y.2.1.fold
  | .outer pub _ acc ys => pub.1 ∈ sizes ∧ (∀ y ∈ ys, Checked tables y) ∧ ys.length ≤ 4 ∧ ∃ y ∈ ys.head?,
      ∃ own : List K, own.length = 7 ∧ Folds pub 65535 own (ys.flatMap fun y => [y.1.acc.2, y.2.2.2]) acc y.2.1.fold
/-- The node has the relations on tuples and passes the tests. -/
def Passes (w : (parts tables).Node) : Prop := w.Holds ∧ tests tables w

/-! ## The nodes that words give -/
section
variable (c : Size) (σ : ℕ → K)
/-- A child, from the forms that its verifier leaves. -/
def childOf (fold : Mach K) (x : Child Q (Core.Out Q)) : (parts tables).Middle × MiddleRun × Size × Evaluation :=
  (middleOf tables c (held σ x.stmt), ⟨x.stmt.map (vk σ), x.rest.read limbs σ, fold⟩,
    c, fun k => Walk.val embAlg σ (x.fresh.1.getD k []), Walk.val embAlg σ x.fresh.2)
/-- The node of each circuit, where `σ` gives each variable its word. -/
def wrapNode : (parts tables).Node :=
  let r := (wholeWrap ops Q.limb c {}).1
  .wrap (middleOf tables c (stated σ)) (c, number c.height fun e => held σ r.1.digits e = 1)
    ⟨c, (r.1.hashed.drop c.inner.descPre.length).map (vk σ), r.1.bits.map (vk σ), r.1.kids.map (·.map (vk σ)),
      Top.runOf limbs embAlg σ (c.inner.top false stack) (Pinned.opened σ) r.1.left.rest, view limbs σ r.2⟩
@[inherit_doc wrapNode] def joinOf : List (Child Q (Core.Out Q)) × Lc Q × Tr Q → (parts tables).Node
  | ([y, z], sw, t) => .join (middleOf tables c (stated σ)) (childOf tables c σ (view limbs σ t) y)
      (childOf tables c σ (view limbs σ t) z) (held σ [sw] 0 = 1)
  | _ => wrapNode tables c σ
@[inherit_doc wrapNode] def joinNode : (parts tables).Node := joinOf tables c σ (wholeJoin ops c {}).1
@[inherit_doc wrapNode] def outerNode (k : ℕ) : (parts tables).Node :=
  let r := (wholeOuter ops c k {}).1
  .outer (c, publicAt c (stated σ) c.lowerKey) (setAt (stated σ) 216 c.words) (c, accOf (stated σ))
    (r.1.map (childOf tables c σ (view limbs σ r.2)))
end

/-! ## The term lists -/

/-- The term lists and placements: of the middle system of a size at table 0 or 1, and of an outer circuit by its byte. -/
structure Files where
  middle : Size → List UInt8
  middlePlace : Size → ℕ → Cert
  outer : ℕ → List UInt8
  outerPlace : ℕ → Cert
variable (f : Files)
/-- The entries and the matrices of the middle systems. -/
def Files.entries (c : Size) : List (ClaimFold.Entry E4) := (Tie.read (f.middle c)).elim [] Stack.keyOf
@[inherit_doc Files.entries] def Files.matrices (c : Size) := (Tie.read (f.middle c)).elim 0 mats
/-- **The tests.** Each circuit's recording stands in its table, the inner verifier hashes short inputs, and the middle lists
hold the inner proof's tables. The program run/AggregateLists.lean runs the tests, with planted faults, on the files of the build. The script run/aggregate-kernel-tree.sh proves them there, in modules that it
generates (see the folder Aggregate/Kernel). Further rows would only narrow the relations, and could empty them. The test `Tie.exact`, which only the program runs, refuses them. -/
def Files.Tested : Prop :=
  (∀ c ∈ sizes, Tree.Rec.tie c.lay 0 (f.middle c) (f.middlePlace c 0) (wholeJoin ops c {}).2 = true ∧
    Tree.Rec.tie c.lay 1 (f.middle c) (f.middlePlace c 1) (wholeWrap ops Q.limb c {}).2 = true ∧ small c = true ∧
    ∃ t ∈ Inner.pinnedClasses, t.1.n = c.ln ∧ ∃ L ∈ Tie.read (f.middle c), Stack.listOk (Stack.wants t.2) c.lay c.ln 19 L = true) ∧
  ∀ o ∈ outers, Tree.Rec.tie o.2.2.2 0 (f.outer o.1) (f.outerPlace o.1) (wholeOuter ops o.2.1 o.2.2.1 {}).2 = true
/-- The node of a table `W` of the middle system, for a wrap at code 1 and a join at code 0. -/
def Files.node (c : Size) (code : ℕ) (W : ℕ → K) : (parts f.entries).Node :=
  let σ v := W ((Core.pinned c).ly.phys (addrOf c.lay (f.middlePlace c code) v))
  if code = 1 then wrapNode f.entries c σ else joinNode f.entries c σ

/-! ## The claims -/

/-- **A witness of the middle system gives a node** on the same statement, which passes. -/
def MiddleFidelity : Prop := ∀ f : Files, f.Tested → ∀ c ∈ sizes, ∀ code ≤ 1, ∀ (st : List K) W, st.head? = some 1 →
  ((Core.pinned c).system code (f.matrices c) st).sys.Witness W → let x := middleOf f.entries c (numbers st)
  Passes f.entries (f.node c code W) ∧
    ((∃ u y, f.node c code W = .wrap x u y) ∨ ∃ y z s, f.node c code W = .join x y z s)

/-- **A witness of an outer system gives a node** that passes. Its children cover the signers, and their levels keep the
bound in the statement. -/
def OuterFidelity : Prop := ∀ f : Files, f.Tested → ∀ o ∈ outers, ∀ (S : Sys K E2 E4) W, Tie.layOf S = o.2.2.2 →
  S.ty = 0 → S.β = β → S.Ms = (Tie.read (f.outer o.1)).elim 0 mats → S.stmt.head? = some 1 → S.Witness W →
  let c := o.2.1; let w := numbers S.stmt
  let n := outerNode f.entries c (fun v => W (S.ly.phys (addrOf o.2.2.2 (f.outerPlace o.1) v))) o.2.2.1
  Passes f.entries n ∧ ∃ ys, n = .outer (c, publicAt c w c.lowerKey) (setAt w 216 c.words) (c, accOf w) ys ∧
    (∀ y ∈ ys, 2 * y.1.level + 63 ≤ w c.bound) ∧ ∀ i ∈ setAt w 216 c.words, ∃ y ∈ ys, ∃ r, i ∈ (y.1.tuple r).set

end Aggregate.Tree
