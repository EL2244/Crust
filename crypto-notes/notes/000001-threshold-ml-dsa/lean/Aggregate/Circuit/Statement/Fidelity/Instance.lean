import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Circuit.Statement.Fidelity.InnerEnd
import Aggregate.Circuit.Statement.Fidelity.ModRecorder
import Aggregate.Circuit.Statement.Fidelity.OnRows
import Aggregate.Circuit.Statement.Fidelity.Pinned
import Aggregate.Circuit.Statement.Fidelity.StackMeaning
/-! # The inner games at one instance of the scheme: definitions and statements

This module fixes one instance of the scheme: the three size classes of the inner proof, the twelve systems of section
10 of specs/aggregate-proof-system.md, the key table's tree, and the calls of the inner hash that registration and the
challenger make. The matrices come from the bytes of the term lists and the places of the digest words from the
placement, while the circuit's own permutation gives the top of the tree of shards and each message digest. `Passed`
says that three tests accept each system's term list and recording, and `NumbersStmt` claims that the numbers of the
build equal the pinned parameters. The claims `Fidelity`,
`Below` and `Joined`
on this instance stand in
`Aggregate/Built/Statement.lean`. -/
open Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Indices Aggregate.Iop.Mod.Scheme Aggregate.Iop.Mod.Systems Aggregate.Iop.Mod.Tables Aggregate.Iop.Oracle

open Classical Finset Aggregate.Circuit
open Aggregate.Iop.Oracle Aggregate.Iop.Events Aggregate.Iop.Placement Aggregate.Iop.Compile
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (System Doms sorts input label cut index base foldReader texts)
open Aggregate.Iop.Fidelity.PinsTie (Row ids₁ par)
open Aggregate.Iop.Fidelity.Pinned (Rest)
open Aggregate.Iop.Fidelity.Tie (read mats placement recorded layOf addrOf)
open Aggregate.Iop.Fidelity.Built (asked hashed cell indexDig)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Expand)
open Aggregate.Iop.KeyLists (Lst Salt Solver bitWords wd)
open Aggregate.Iop.Mod.Compiled (own pinOf)
open Aggregate.Iop.Mod.Scheme (Fixed Bundle SolverOk sysOf build closedForm)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

/-- The three size classes of the inner proof, at nu = 8, 10 and 12. Each row holds the build's numbers for that class,
the fixed parameters of the inner proof, and its tables. -/
def classes : List Row :=
  [⟨All.moved Pins.c8, pins8, tabs8⟩, ⟨All.moved Pins.c10, pins10, tabs10⟩,
    ⟨All.moved Pins.c12, pins12, tabs12⟩]

/-- The domains of the inner hash for this scheme. They equal `PinsTie.doms`, except for the key table's tree. Its rows
take 0xd800a + 2^8 (n mod 16) and its nodes take 0xd800b + 2^8 (n mod 16), with n = nu. -/
def doms : Doms :=
  { PinsTie.doms with
    regLeaf := fun n => 10 + 2 ^ 8 * (n % 16) + 2 ^ 14 * 6 + 2 ^ 18 * 3
    regNode := fun n => 11 + 2 ^ 8 * (n % 16) + 2 ^ 14 * 6 + 2 ^ 18 * 3 }

/-- The size class of row `x` as the inner transcript reads it, with the parameters and tables of `x`. Its fixed first
words are `vk`, the length word |st| + pad + 10,272, then 3 + 2^17 and `par`. It also holds the count of padding
words, the count 10,272 of digest words, the tag `doms.tag`, and the row and node domains of the key table's tree and
of the inner proof's trees. -/
def cls (x : Row) : Ran.Class :=
  ⟨x.pins, x.tabs, ids₁, 1,
    x.c.vk ++ [x.said true + x.pad true + 10272] ++ (3 + 2 ^ 17) :: par x.pins, x.pad true, 10272, 4,
    doms.tag, doms.regLeaf x.pins.n, doms.regNode x.pins.n, doms.leaf, doms.node⟩

/-- The steps of the inner verifier after its first message, for size class `x`. `Top.innerSteps` builds them from the
numbers `All.top`, the rows of the arithmetic table, one draw in E_4, the Boolean half and the opening. The
companion `kind` joins these steps with `cls x` and the prefix of the descriptor. -/
noncomputable def steps (x : Row) : List (Step K) :=
  Top.innerSteps limbs embAlg (All.top x.c ⟨0, 0, 4⟩)
    (Rows.machineSteps limbs embAlg (x.tabs.rm Fields.β ∅ 0)) [drawE limbs embAlg 1 first]
    (BoolHalf.steps limbs embAlg x.c.n) (Opening.steps limbs embAlg x.c.sched)
@[inherit_doc steps]
noncomputable def kind (x : Row) : Shown.Kind := ⟨cls x, fun _ _ => none, steps x, x.c.descPre⟩

section Files
variable (name : ℕ → sorts.Dig) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert)

/-- The system of byte `b`, if `b` has a circuit, a size class with the same nu, an entry in `Systems.systems` with byte
`b`, and a term list `file b` that parses. It holds the key `name b`, the dimensions of the circuit and the layout,
`Stack.keyOf` of the parsed list, and the free coordinates, where `ClaimFold.zOf` gives no constant. It also holds the
`kind` of its size class, the circuit's `height`, the circuit's program `All.verify`, and the run of the inner
verifier at the numbers `All.top` on an assignment. -/
noncomputable def system (b : ℕ) : Option (Shown.System Rest) :=
  (All.circuitOf b).bind fun y => (classes.find? fun x => x.c.n = y.c.n).bind fun x =>
  (Systems.systems.find? fun c => c.pin.byte = b).bind fun c => (Tie.read (file b)).map fun L =>
    { pinned := ⟨name b, y.S.mu, y.S.m, y.cz, y.c.n, y.k, c.pin.ly.mu, c.pin.ly.sl, c.pin.ly.cut,
        Stack.keyOf L, univ.filter fun k => ClaimFold.zOf y.S.mu y.S.m y.cz k = none⟩
      kind := kind x, levels := y.height, verify := All.verify ops Q.limb y 0
      ran := fun X σ o => Top.runOf X embAlg σ (All.top y.c y.S) (Pinned.opened σ) o.rest }

/-- The system bytes of the scheme, both bytes of each pair of `All.pairs` in order. The companion `systems` lists `system
name file b` for each such byte `b` where it is defined. -/
def bytes : List ℕ := All.pairs.flatMap fun b => [b.1, b.2]
@[inherit_doc bytes]
noncomputable def systems : List (Shown.System Rest) := bytes.filterMap (system name file)

/-- Tests the term list bytes `l` of system byte `byte` against the wanted tables `W`. It requires that `byte` has a
layout and a circuit, that `l` parses, that the circuit's size class is `ln` with `mu` and `m` equal to the layout's
`MU` and `M`, and that `Stack.listOk` accepts. In any other case it returns false. -/
def stackTest (W : List Stack.Want) (ln byte : ℕ) (l : List UInt8) : Bool :=
  match Tie.lays.lookup byte, All.circuitOf byte, Tie.read l with
  | some ly, some x, some L =>
    x.c.n = ln && x.S.mu = ly.MU && x.S.m = ly.M && Stack.listOk W ly ln x.cz L
  | _, _, _ => false

/-- Three tests return true for every system byte `b` in `bytes`. `Tie.tie` accepts the term list `file b`, the placement
data `P b` and the circuit's recording, so the whole recording stands in table 0. For some size class of
`pinnedClasses`, `stackTest` accepts `file b` at the nu of that size class and against `Stack.wants` of its tables,
the inner proof's fixed tables. This test requires that nu to be the nu of the circuit of `b`. `Built.small b` holds,
so the recording hashes only short inputs. -/
def Passed : Prop :=
  ∀ b ∈ bytes, Tie.tie b (file b) (P b) (All.recording ops Q.limb b) = true ∧
    (∃ c ∈ pinnedClasses, stackTest (Stack.wants c.2) c.1.n b (file b) = true) ∧
    Built.small b = true

end Files

/-- The key table of shard `S` in half `π`, at offset `i`, row `c` and coefficient `u`. Row 37 + 2 t + cl holds entry (t,
cl) of the key's digest matrix, reduced modulo the prime of half `π`. Rows below 37 are the ML-DSA rows of section 3
of specs/aggregate-inner-proof.md. -/
noncomputable def rowsOf (eA : Expand) (S : Shard) (π i c u : ℕ) : ℤ :=
  if 37 ≤ c then S.M i ((c - 37) / 2) ((c - 37) % 2) u % Decode.qHalf π
  else Built.rowsOf eA ⟨S.nKeys, S.pk, S.absent, 0, 0⟩ π i c u

section Tree
variable (X : Model K Q) (T : Built.Tree)

/-- The Merkle leaf of the key table at index `i`: half 0's first 292 + np values, then half 1's first 144 + np, two to a
word. With r = 13 - cap, the index gives the position k = (i >> r) mod 512 and y = (i >> (9 + r)) 2^r + i mod 2^r. -/
noncomputable def leaf (i : ℕ) : List K :=
  let n := T.x.pins.n
  let r := 13 - T.x.pins.capLog
  let item (π : Fin 2) := leafItem pinned Fields.β ⟨T.rows, ∅, fun _ => [], 0⟩ n π
    (i / 2 ^ r % 512, i / 2 ^ (9 + r) * 2 ^ r + i % 2 ^ r)
  (List.range ((292 + np n) / 2)).map (item 0) ++
    (List.range ((144 + np n) / 2)).map (item 1)

/-- The domain of a hash in the key table's tree: the row domain when the list `rest` of steps below is empty, else the
node domain. The companions are `node`, the hash input at an index, `descriptor`, the shard's descriptor input,
`wordAt`, the input at a position under the commitment, and `treeCells`, the hash inputs of the whole tree. -/
def dom (rest : List ℕ) : ℕ := if rest = [] then doms.regLeaf T.x.pins.n else doms.regNode T.x.pins.n
@[inherit_doc dom]
noncomputable def node : List ℕ → ℕ → List K
  | [], i => leaf T i
  | a :: rest, i => (List.range (2 ^ a)).flatMap fun j =>
      hashed X T.salt 1 (dom T rest) (node rest (2 ^ a * i + j))
@[inherit_doc dom]
noncomputable def descriptor (nKeys : ℕ) : List K :=
  T.x.c.descPre.map Fields.word ++ Fields.word nKeys ::
    (List.range (2 ^ T.x.pins.capLog)).flatMap fun e =>
      hashed X T.salt 1 (dom T T.steps) (node X T T.steps e)
@[inherit_doc dom]
noncomputable def wordAt (p : Oracle.Pos) : sorts.Ws :=
  (WalkGame.locate (T := sorts) [⟨0, 0, T.x.pins.capLog, T.steps, label 0 0, label 0 0, 0⟩] p).elim
    default fun a => input (node X T a.2.1 a.2.2)
@[inherit_doc dom]
noncomputable def treeCells : List (Oracle.Cell sorts) :=
  T.steps.tails.flatMap fun rest => (List.range (2 ^ (22 - rest.sum))).map fun i =>
    cell T.salt 1 (dom T rest) (node X T rest i)

end Tree

variable {Nw : ℕ} (X : Model K Q) (F : Scheme.Fixed Nw) (keys : List Bytes) (ms : List (Mat pinned))
  (σ : Salt)

/-- Shard `t` of the key list under its size class. Keys past the end of the list are the absent key `F.absent`, and the
digest matrix of key `i` comes from `ms`. The companion `tree` gives that shard's size class, key table rows and salt. -/
noncomputable def shard (t : ℕ) : Shard :=
  (classOf keys.length).reg
    ⟨keys.length, fun i => keys.getD i F.absent, F.absent, fun i => entry pinned (ms.getD i 0)⟩ t
@[inherit_doc shard]
noncomputable def tree (t : ℕ) : Built.Tree :=
  ⟨(classes.find? fun x => x.c.n = (classOf keys.length).ln).getD
      ⟨Pins.c8, pins8, tabs8⟩,
    rowsOf F.eA (shard F keys ms t), Built.saltOf σ⟩

/-- The call of `Register` as the inner games see it. It holds the salt, the height of the tree of shards, the descriptor
input of each shard with keys as its commitment, and the hash inputs of each shard's tree. A shard with no key has no
commitment. -/
noncomputable def regCall : Call index where
  salt := Built.saltOf σ
  depth := (classOf keys.length).lc - (classOf keys.length).ln
  com t := let n := (shard F keys ms t).nKeys
    if 0 < n then some (input (descriptor X (tree F keys ms σ t) n)) else none
  word t := wordAt X (tree F keys ms σ t)

/-- The inputs of the inner hash that `Register` makes. For each shard with keys, these are its descriptor under domain
0x1d and the rows and nodes of its key table's tree. Then come the nodes of the tree of shards under domain 0x1e,
height by height. -/
noncomputable def regCells : List (Oracle.Cell sorts) :=
  let c := regCall X F keys ms σ
  ((List.range (2 ^ c.depth)).flatMap fun t => (c.com t).elim [] fun w =>
    cell c.salt 0 0x1d w.1 :: treeCells X (tree F keys ms σ t)) ++
  (List.range c.depth).flatMap fun h => (List.range (2 ^ (c.depth - 1 - h))).map fun j =>
    cell c.salt 0 0x1e (indexDig X c h (2 * j) ++ indexDig X c h (2 * j + 1))

/-- The key of the system with byte `b`, read from `F.key` as a digest of the inner hash. -/
noncomputable def names (b : ℕ) : sorts.Dig := fun i => Fields.word (F.key (Fin.ofNat _ b) i).val

/-- The fixed data of the instance, built from `F` by `closedForm` with the solver `sol`. The inner hash on the circuit's
model of the permutation gives the top of the tree of shards and each message digest, the term list files give the
matrices, and the placement gives the physical address of each digest word. `closedForm` then supplies the rows and
the extractor. -/
noncomputable def fixed (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (sol : Solver) : Scheme.Fixed Nw :=
  closedForm
    { F with
      root := fun keys ms σ i => let c := regCall limbs F keys ms σ
        KeyLists.wd (Ran.num ((indexDig limbs c c.depth 0).getD i 0))
      dig := fun s code i => KeyLists.wd (Ran.num ((hashed limbs (fun j => Fields.word (s.getD j 0).val) 1
        doms.msgList (code.map fun w => Fields.word w.toNat)).getD i 0))
      Ms := fun b => (Tie.read (file b.val)).elim (F.Ms b) mats
      clear := fun b c a => ((system (names F) file b.val).bind fun y => y.whole.1.1[c]?.map fun l =>
        (pinOf Compiled.own b).ly.phys (addrOf (layOf (Scheme.sysOf F b [])) (P b.val)
          (((l.left.rest.1.clear.getD a []).head?.map Prod.fst).getD 0))).getD 0 } sol

/-- The play that bundle `z` gives at inner proof `c`, with system `y` and placement `pl`, on the circuit's own
permutation. It holds `regCall`, each entry's shard, bitmap, messages and message digest, the top read from the header
`com`, the assignment that `pl` gives, and the keys, matrices and key table rows of entry `c`'s shard with the
trapdoor `ce` read on that shard. `Built.chained` supplies the chains of the inner transcript and of the fold from the
recording, and `ch` only fills those two fields of its argument. -/
noncomputable def play (com : Words Nw) (z : Scheme.Bundle) (c : ℕ) (ce : Trapdoor) (y : Shown.System Rest)
    (pl : Placement) (ch : Oracle.Chain sorts) : Play Rest where
  toPlay := Built.chained
    { call := regCall limbs F keys ms σ
      y := y
      shard := fun j => (z.nm j).1.t
      bm := fun j => inK (bitWords (z.nm j).1.bm y.kind.bms)
      msgList := fun j => texts (z.nm j).2
      dg := fun j i => Fields.word (F.dig (saltOf com) (MessageClaim.code (z.nm j).2) i).val
      root := fun i => Fields.word (com.at (1 + i)).val
      u := limbs.U
      σ := asg (Scheme.sysOf F z.cls []) pl z.W
      c := c, inner := ch, fold := ch
      rows := (tree F keys ms σ (z.nm c).1.t).rows
      reg := ⟨0, fun _ => [], [], 0, 0⟩, trapdoor := ⟨none, 0, 0⟩ }
  keys := shard F keys ms (z.nm c).1.t
  trap := (shape z.cls).onShard ce (z.nm c).1.t

/-- The inputs of the inner hash that the challenger makes for play `p`. They are each entry's message digest, then the
last call of each prefix of the inner transcript and of the fold. For inner proof `p.c` they add its descriptor, its
path in the tree of shards, and the rows and nodes of every Merkle opening in its run, each under the domains of its
tree. -/
noncomputable def playCells (p : Shown.Play Rest) : List (Oracle.Cell sorts) :=
  let s := p.call.salt
  (List.range p.y.pinned.k).map (fun j =>
    Cell.hash s (base doms).msgLab ((base doms).code (p.msgList j))) ++
  (p.inner.prefixes ++ p.fold.prefixes).map Oracle.Chain.last ++
  (p.y.whole.1.1[p.c]?).elim [] fun l =>
    cell s 0 0x1d (l.hashed.map (vk p.σ)) :: l.kids.map (fun w => cell s 0 0x1e (w.map (vk p.σ))) ++
    (p.y.ran (Shown.unit p.u) p.σ l.left).opened.flatMap fun o =>
      cell s 1 (p.y.kind.cls.doms o.tree).1 o.row :: o.kids.map (cell s 1 (p.y.kind.cls.doms o.tree).2)

/-- This statement claims that the parameters and tables of `classes` are the fixed ones, and that `bytes` lists the bytes
of the twelve systems in order. It claims that the layouts used by the tests are those of the twelve systems. It also
claims that at nu = 8, 10 and 12 the length word of the inner transcript is 10,408, 10,536 and 10,584, and that the
row domain of the key table is 886,794, 887,306 and 887,818. Finally, it claims that the sum `x.c.lw0 + x.c.lw1` is
262, 294 and 358. -/
def NumbersStmt : Prop :=
  classes.map (fun x => (x.pins, x.tabs)) = pinnedClasses ∧
  bytes = Systems.systems.map (·.pin.byte) ∧
  (∀ gm Ms st, Tie.lays = Systems.systems.map fun c => (c.pin.byte, layOf (c.pin.sys gm Ms st))) ∧
  classes.map (fun x => (x.c.n, (cls x).before.getD 7 0, (cls x).regLeaf, x.c.lw0 + x.c.lw1)) =
    [(8, 10408, 886794, 262), (10, 10536, 887306, 294), (12, 10584, 887818, 358)]

end Aggregate.Iop.Mod.Fidelity.End
