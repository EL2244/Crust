import Aggregate.Outer.Statement.Compiled
import Aggregate.Outer.Statement.Indices
import Aggregate.Outer.Statement.KeyLists
/-! # The aggregate scheme's verifier at its fixed parameters

This module fixes the twelve systems with their size classes, the header words of a key list, the statement of the
outer relation (section 8 of specs/moraine-two-layer.md) and the acceptance test of the aggregate verifier (section 9). It states the
two hypotheses on the open functions, the fidelity of the circuit and the
success of the extractor. The bound for this verifier is `Aggregate.Built.Headline`.
A closed form fixes the constraint predicate and takes a
list decoder at level 0 as the extractor, and there a hypothesis on the solver replaces the two. A layout statement
fixes the statement lengths, the count of free accumulator coordinates and the reading of header words. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Compile Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Compressed

open Classical Finset Aggregate.Iop.Oracle Aggregate.Iop.Chains Aggregate.Iop.Compile
open Aggregate.Iop.CompileOuter (sorts wordSorts Words stmtOf wordGame nums)
open Aggregate.Iop.Entries (Bytes Expand Entry Call gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr SName sName wd saltOf bitWords bitsOfK Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

namespace Aggregate.Iop.Mod.Scheme

/-- Registration refuses the key list `l` if `KeyLists.Refuses l` holds or if `l` has more than 16,128 keys (TooMany).
`KeyLists.Refuses` gathers the refusals that Register makes on a list in the form with the ring digest. The test for a
short matrix, step 5 of Register, is not part of this predicate, since the game makes it. -/
def Refuses (l : Lst) : Prop := KeyLists.Refuses l ∨ 16128 < l.length

/-- This structure holds the functions that the bound leaves open: `gen` and `sign` have the types of key generation and
signing and no game or bound reads them, `eA` stands for ExpandA of ML-DSA, and `absent` is the absent key. `root` computes top from the keys, one
digest matrix for each index and the salt, `dig` computes the message digest from the salt words and a code, `key`
gives a system's key, and `Ms` gives its matrix entries. `e` and `e4` read two and four words as elements of E_2 and
E_4, lowest limb first by `low2` and `low4`, `rows` is the constraint predicate on a witness, `clear b c y` is the
address in the witness of digest word `y` of inner proof `c`, and `ext` is the extractor. -/
structure Fixed (Nw : ℕ) where
  gen : (Fin 32 → Fin 256) → Bytes × Bytes
  sign : Bytes → Bytes → Bytes → Option Bytes
  eA : Expand
  absent : Bytes
  root : List Bytes → List (Mat pinned) → Salt → Dig7
  dig : List Word → List W → Dig7
  key : Cls → Dig7
  Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4
  e : Word × Word ≃ E2
  e4 : (Fin 4 → Word) ≃ E4
  low2 : ∀ a b, e (a, b) = of2 a b
  low4 : ∀ v, e4 v = of4 (v 0) (v 1) (v 2) (v 3)
  rows : Cls → (ℕ → Fields.K) → Prop
  clear : Cls → ℕ → ℕ → ℕ
  ext : Cls → Words Nw → Words Nw → (ℕ → ℕ → Fields.K) → Option (ℕ → Fields.K)

variable {Nw : ℕ} (F : Fixed Nw)

/-- The header words of a key list `l`, with matrices `ms` and salt `σ`, cut to `Nw` words. Word 0 is 0x7d + 2^8 u + 2^32
N, where u is 1 exactly if every weight is 1. The seven words of `F.root`, the salt words and, when u is 0, one word
per weight follow it. -/
noncomputable def build (l : Lst) (ms : List (Mat pinned)) (σ : Salt) : Words Nw :=
  let u := if ∀ x ∈ l, x.2 = 1 then 1 else 0
  ⟨(wd (0x7d + 2 ^ 8 * u + 2 ^ 32 * l.length) :: List.ofFn (F.root (l.map Prod.fst) ms σ) ++
    (chunks8 (List.ofFn σ)).map BitVec.toFin ++
    if u = 1 then [] else l.map fun x => wd x.2).take Nw, List.length_take_le _ _⟩

/-- The twelve system bytes, each with `lc`, `ln` and the count `k` of inner proofs, as in section 2 of specs/moraine-two-layer.md. Here
`ln` is nu, and `lc - ln` is the height `ht` of the tree of shards. -/
def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(16, 8, 8, 1), (18, 8, 8, 1), (20, 8, 8, 4), (22, 8, 8, 4), (24, 10, 10, 1), (26, 10, 10, 1),
    (28, 10, 10, 4), (30, 10, 10, 4), (48, 14, 12, 1), (50, 14, 12, 1), (52, 14, 12, 4),
    (54, 14, 12, 4)]

/-- `shape` gives the size class `(lc, ln)` that a system byte names in `table`. `innerCount` gives the count `k` of inner
proofs that the byte names. A byte outside `table` gives `(0, 0)` and 0 inner proofs. -/
def shape (b : Cls) : Indices.Class :=
  ((table.lookup b.val).map fun x => ⟨x.1, x.2.1⟩).getD ⟨0, 0⟩
@[inherit_doc shape]
def innerCount (b : Cls) : ℕ := ((table.lookup b.val).map fun x => x.2.2).getD 0

/-- The byte `b` is a system byte, its size class is the size class of a key list of `n` keys, and `n` lies from 1 to
16,128. -/
def Serves (b : Cls) (n : ℕ) : Prop :=
  table.lookup b.val ≠ none ∧ shape b = classOf n ∧ 1 ≤ n ∧ n ≤ 16128

/-- `nv` is NV = MU + MR + 6 for the system's parameters, and `cz` is CZ, which is 21 at nu = 12 and 19 otherwise. `len`
is the length of the statement, 36 + 4 NV + k (ht + 2^nu / 64 + 7), or 1 for a byte that is no system byte. -/
def nv (b : Cls) : ℕ := (pinOf own b).MU + (pinOf own b).M + 6
@[inherit_doc nv]
def cz (b : Cls) : ℕ := if (shape b).ln = 12 then 21 else 19
@[inherit_doc nv]
def len (b : Cls) : ℕ := if table.lookup b.val = none then 1 else
  36 + 4 * nv b + innerCount b * ((shape b).lc - (shape b).ln + 2 ^ (shape b).ln / 64 + 7)

/-- A value of this type gives an entry and a message list for each number of an inner proof. An entry names a shard, a
pair list and a bitmap, as in section 9 of specs/moraine-two-layer.md. -/
abbrev Names : Type := ℕ → Entries.Entry × MsgList

/-- Word `i` of row `j` of the message table of the message list `R`. Rows below 64 + the length of `R` hold the words of
message `j - 64` of `R`, so the 64 spare rows all hold the first message, and rows from there on are zero. -/
def word (R : MsgList) (j i : ℕ) : W :=
  if j < 64 + R.length then sw (R.getD (j - 64) []) i else 0

/-- `accWords` lists coordinates NV - 1 down to 0, a fixed one as its constant and three zero words and a free one as the
next four words of `free`, and then the value as the four words of `free` from 4 (CZ + 23). `payload` lists, for each
inner proof, the lc - ln binary digits of its shard (lowest first), its bitmap in 2^ln / 64 words, and `F.dig` of the
salt words and the code of its message list. `statement` is the statement of section 8 of specs/moraine-two-layer.md: 1, 65535, the
system's key, words 1 to 7 of `com` as top, the salt words, nine zeros, the accumulator's words and the payload. -/
def accWords (b : Cls) (free : ℕ → Word) : List Word :=
  let z := zOf (pinOf own b).MU (pinOf own b).M (cz b)
  ((List.finRange (nv b)).reverse.flatMap fun k => match z k with
    | some c => [wd c.toNat, 0, 0, 0]
    | none => (List.range 4).map fun l => free (4 * #{k' | k < k' ∧ z k' = none} + l)) ++
  (List.range 4).map fun l => free (4 * (cz b + 23) + l)
@[inherit_doc accWords]
def payload (b : Cls) (com : Words Nw) (x : Names) : List Word :=
  (List.range (innerCount b)).flatMap fun c =>
    (List.range ((shape b).lc - (shape b).ln)).map (fun l => wd ((x c).1.t.testBit l).toNat) ++
      bitWords (x c).1.bm (2 ^ (shape b).ln / 64) ++
      List.ofFn (F.dig (saltOf com) (code (x c).2))
@[inherit_doc accWords]
def statement (com : Words Nw) (b : Cls) (x : Names) (free : ℕ → Word) : List Word :=
  [1, 65535] ++ List.ofFn (F.key b) ++ (List.range 7).map (fun i => com.at (1 + i)) ++ saltOf com ++
    List.replicate 9 0 ++ accWords b free ++ payload F b com x

/-- The constraint system of system `b` on the statement `st`. It uses the system's parameters and grinding value `gm`,
the matrices `Ms b`, and the statement words read as elements of K. -/
noncomputable def sysOf (b : Cls) (st : List Word) : Sys Fields.K E2 E4 :=
  (pinOf own b).sys ((kindOf own b).elim 0 Kind.gm) (F.Ms b) (st.map fun w => Fields.word w.val)

/-- Step 10 of the aggregate verifier: Tab(A) + Msg(A) equals the accumulator's value. Coordinate `k` of the point A is
element NV - 1 - k of the four-word elements read from statement word 32 onward, the value is element NV, and Msg uses
the message tables of the named message lists. -/
def AccTrue (b : Cls) (st : List Word) (x : Names) : Prop :=
  let el i := F.e4 fun l => st.getD (32 + 4 * i + l) 0
  (sysOf F b st).tab (fun k => el (nv b - 1 - k)) +
    entrySum (pinOf own b).MU (pinOf own b).M
      (mtEntries (shape b).ln (innerCount b) fun c => word (x c).2)
      (fun k => el (nv b - 1 - k)) = el (nv b)

/-- Item 4 of the constraint system: for each i < 2^sl, the witness at the physical address of logical address top - 2^sl
+ i holds statement word i. Words past the end of the statement count as zero. -/
def Holds (b : Cls) (st : List Word) (W : ℕ → Fields.K) : Prop :=
  let ly := (pinOf own b).ly
  ∀ i < 2 ^ ly.sl, W (ly.phys (ly.top - 2 ^ ly.sl + i)) = Fields.word (st.getD i 0)

/-- The outer verifier's reading of proof words on the twelve systems, with `e`, `e4`, the matrices `Ms` and the statement
lengths `len`. `oracle` is the game of the outer hash's calls over this reading. -/
noncomputable abbrev reading := wordBuild own Nw F.e F.e4 F.Ms len
@[inherit_doc reading]
noncomputable abbrev oracle := game own (wordGame Nw F.e F.e4 F.Ms len) (reading F)

/-- What the extraction yields for one aggregate. `cls` is the system byte, `nm` the entries and message lists of its
inner proofs, `acc` the accumulator's free words, and `W` the witness of the outer constraint system. -/
structure Bundle where
  cls : Cls
  nm : Names
  acc : ℕ → Word
  W : ℕ → Fields.K

/-- The bundle is sound for the key list `com`. The system serves the list's size, each inner proof's entry passes step 4
of the aggregate verifier with a message list as long as its bitmap's weight and with messages of at most 207 bytes.
The witness holds the statement and meets `rows`, and the accumulator is true. -/
def Passes (com : Words Nw) (y : Bundle) : Prop :=
  let st := statement F com y.cls y.nm y.acc
  Serves y.cls (listSize com) ∧
    (∀ c < innerCount y.cls, (shape y.cls).Step4 (listSize com) (y.nm c).1 ∧
      (y.nm c).2.length = #(y.nm c).1.bm ∧ ∀ M ∈ (y.nm c).2, M.length ≤ 207) ∧
    Holds y.cls st y.W ∧ F.rows y.cls y.W ∧ AccTrue F y.cls st y.nm

/-- A `Given` is what the verifier takes from the forger: `com` holds the key list's header words, `call` is the call with
its arguments, and `bytes` are the aggregate's bytes. A `Seen` adds what the verifier holds at its end: the entries
`es`, the accumulator's free words `acc`, the outer verifier's run `run`, and the log `log` of the outer hash's calls. -/
structure Given (Nw : ℕ) where
  com : Words Nw
  call : Call
  bytes : Bytes
@[inherit_doc Given]
structure Seen (Nw : ℕ) extends Given Nw where
  es : ℕ → Entries.Entry
  acc : ℕ → Word
  run : Compile.Run (sorts (wordSorts Nw) Fields.K)
  log : DB (Compile.Cell (sorts (wordSorts Nw) Fields.K)) (Fin 110 → Word)

/-- `Seen.cls` is the system byte held in the chain of the outer verifier's run. `Seen.nm` gives each entry with its
message list as in step 7 of the aggregate verifier, and `Seen.stmt` is the statement of step 8. `Built.Sub.pairs` is the
output of step 11 as pairs: the pair lists joined for VerifyEach, or the rising union of the entries' indices, each
with the one message, for Verify. -/
def Seen.cls (a : Seen Nw) : Cls := a.run.chain.cls
@[inherit_doc Seen.cls]
def Seen.nm (a : Seen Nw) : Names := fun c => (a.es c, (shape a.cls).msgList a.call (a.es c))
@[inherit_doc Seen.cls]
def Seen.stmt (a : Seen Nw) : List Word := statement F a.com a.cls a.nm a.acc

/-- The verifier accepts the check `a` under the trusted identifier `id`. The log holds a value `u` at the header `a.com`
whose `cv` under `oracle F` equals that of `id`. The system serves the header's count of keys, the call is well formed
with messages of at most 207 bytes, every entry passes step 4 of the aggregate verifier, and the entries pass step 5.
The run uses the header `a.com`, and the first message of the outer hash carries exactly the statement `a.stmt`. The
outer verifier accepts on the logged calls, and the accumulator passes the final test `AccTrue`. -/
def Tested (id : Fin 110 → Word) (a : Seen Nw) : Prop :=
  let s := shape a.cls
  let n := listSize a.com
  (∃ u, a.log (.keys a.com) = some u ∧ (oracle F).cv u = (oracle F).cv id) ∧ Serves a.cls n ∧
    (a.call.Ok n ∧ Short207 a.call ∧ (∀ c < innerCount a.cls, s.Step4 n (a.es c)) ∧
      s.Step5 (innerCount a.cls) a.es a.call) ∧ a.run.list = a.com ∧
    stmtOf Nw (len a.cls) a.run.chain.start.msg = (a.stmt F).map (fun w => Fields.word w.val) ∧
    (oracle F).Accepted a.log a.run ∧ AccTrue F a.cls (a.stmt F) a.nm

/-- The words committed at level 0 of the opening (tree 1), as the log `L` answers them for the root in the verifier's
run. Row `x` gives its words as elements of K. -/
noncomputable def firstWord (a : Seen Nw)
    (L : DB (Compile.Cell (sorts (wordSorts Nw) Fields.K)) (Fin 110 → Word)) : ℕ → ℕ → Fields.K :=
  fun x => (checkOf own (reading F) a.cls).first
    (((oracle F).flat L a.run.chain.start).words 1 (CompileOuter.leaf x))

/-- Fidelity of the circuit as the bound uses it. For every system byte, key-list header, names and accumulator words, a
witness of the constraint system on the resulting statement meets `rows`. -/
def Fidelity : Prop :=
  ∀ com b x acc w, table.lookup b.val ≠ none →
    (sysOf F b (statement F com b x acc)).Witness w → F.rows b w

/-- The extractor succeeds when list decoding at level 0 does. The claim covers each system `b`, header `l`, message `m`
of round 0, and table `f` of level-0 words that is zero from the system's column count on. If the list of candidate
witnesses `Candidates` of `f` holds a witness of the constraint system that `b`, `l` and `m` fix, then `F.ext b l m f`
returns a witness of that system. -/
def ExtOk : Prop :=
  ∀ b l m f, ∀ kd ∈ kindOf own b, ∀ lv ∈ kd.levels.head?,
    (∀ x t, (pinOf own b).cols ≤ t → f x t = 0) →
    (∃ w ∈ Candidates cm kd.mu lv f, (Compiled.sysOf own (reading F) b l m).Witness w) →
    ∃ w ∈ F.ext b l m f, (Compiled.sysOf own (reading F) b l m).Witness w

/-- The solver does the interpolation of list decoding at level 0 of each system. It solves the task on the points cm(x)
of the level-0 code and its degree bound, at some multiplicity `m` and counts `B`, `M` with `M` at most m (A - 1),
where A is the level's agreement. -/
def SolverOk (sol : Solver) : Prop :=
  ∀ b, ∀ kd ∈ kindOf own b, ∀ lv ∈ kd.levels.head?, ∃ m B M, M ≤ m * (lv.A - 1) ∧
    Solves (fun x : Fin (rowsOf kd.mu lv) => cm x) (degOf kd.mu lv) m B M
      (sol b kd.mu lv)

/-- This instance replaces `rows` and `ext` in `F` and keeps every other field. The new `rows` requires zero words at
logical addresses from `top` on, items 1, 2 and 3 of the constraint system on the system's own matrices, and the
condition `Keccak.Item5` on the banks. The new `ext` is the list decoder `Decoder.extGS` at level 0 with the solver
`sol`. -/
noncomputable def closedForm (sol : Solver) : Fixed Nw :=
  { F with
    rows := fun b w => let S := sysOf F b []
      (∀ y, S.ly.top ≤ y → w (S.ly.phys y) = 0) ∧ S.Items12 w ∧
        (∀ x < 2 ^ S.ly.m, S.MW w 3 x = 0) ∧ Keccak.Item5 S.β S.ly w
    ext := fun b l m f => (kindOf own b).bind fun kd => kd.levels.head?.map fun lv =>
      extGS cm kd.mu lv (sol b kd.mu lv) (Compiled.sysOf own (reading F) b l m).Witness f }

/-- The `table` lists the twelve pinned systems with their byte, size class, count of inner proofs and `cz`, and the
statement lengths 227 to 524 that `len` gives. For every `F` and listed system, `statement` has length `len b` and the
accumulator has `cz b + 23` free coordinates. For a list that `Refuses` does not reject and `Nw` at least 16143, the
header from `build` holds the count of keys, starts with the version byte, carries the Merkle root in words 1 to 7,
and carries the salt with the low five bits of word 5 cleared. -/
def LayoutStmt : Prop :=
  table.map (fun x => (x.1, x.2.2.1, x.2.2.2, cz (Fin.ofNat _ x.1))) =
    Systems.systems.map (fun c => (c.pin.byte, c.ln, c.k, c.Cz)) ∧
  table.map (fun x => len (Fin.ofNat _ x.1)) =
    [227, 227, 276, 276, 239, 239, 324, 324, 293, 293, 524, 524] ∧
  ∀ (Nw : ℕ) (F : Fixed Nw), (∀ b : Cls, table.lookup b.val ≠ none →
      (∀ com x acc, (statement F com b x acc).length = len b) ∧
      #{k | zOf (pinOf own b).MU (pinOf own b).M (cz b) k = none} = cz b + 23) ∧
    ∀ l ms σ, 16143 ≤ Nw → ¬ Refuses l → let com := build F l ms σ
      listSize com = l.length ∧ (com.at 0).val % 2 ^ 8 = 0x7d ∧
        (∀ i : Fin 7, com.at (1 + i) = F.root (l.map Prod.fst) ms σ i) ∧
        saltOf com = ((chunks8 (List.ofFn σ)).map BitVec.toFin).mapIdx cleared

end Aggregate.Iop.Mod.Scheme
