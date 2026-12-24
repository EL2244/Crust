import Aggregate.Inner.Statement.Modulus
import Aggregate.Outer.Statement.Decoder
import Aggregate.Outer.Statement.Entries
import Aggregate.Outer.Statement.MessageClaim
import Aggregate.Outer.Statement.PinnedReading
/-! # Two forms of the aggregate verifier at their fixed parameters

This module instantiates the game of the outer proof for two forms of the aggregate verifier, `each` and `wide`, which
both use the ring digest and key lists of at most 16,320 keys. The form `each` has the systems of section 1 of specs/two-layer-variants.md: a check takes pair
lists or one message and builds the statement of section 8 of specs/moraine-two-layer.md.
In `wide` a check takes one message, parses a bitmap over the whole key list, and puts the bitmap's words and the
message's 27 words into the statement. The module defines key addresses, salts, the refusals of registration, the
header words, the accumulator's words, the check that accepts an aggregate under an outer proof, and the extractor's
reading of the level-0 tree. It then defines the hypotheses on the fidelity of the circuit and on
the extractor, and an instance whose extractor is a list decoder. It states one claim, on the header words,
and no bound. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Compile Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.RingPair Compressed

open Classical Finset Aggregate.Iop.Oracle Aggregate.Iop.Chains Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Decode

namespace Aggregate.Iop.KeyLists

/-- The address of a key, as 8 bytes. It is the first 8 bytes of the key's `tr`, as in step 4 of `Register`. -/
abbrev Addr : Type := Fin 8 → Fin 256
/-- A salt: 56 bytes. -/
abbrev Salt : Type := Fin 56 → Fin 256
/-- A digest of the inner hash, which has seven words. -/
abbrev Dig7 : Type := Fin 7 → Word
/-- The coefficients modulo `RingPair.P` that the matrix reader returns for one key. The first 4,096 form the part a and
the last 4,096 form the part b. -/
abbrev Vals : Type := Fin 8192 → Fin RingPair.P
/-- A list of keys, given to `Register`. Entry `i` holds the bytes of the key at index `i` and its weight. -/
abbrev Lst : Type := List (Bytes × ℕ)

instance : NeZero RingPair.P := ⟨by decide⟩

/-- The value `tr` of a key: SHAKE256 of the key's bytes, 64 bytes long. Step 2 of `Register` computes it for each key. -/
def tr (pk : Bytes) : Bytes := Circuit.Rounds.Shake.shake256 (Circuit.bytesToBits pk) 64

/-- The address of a key: the first 8 bytes of its `tr`. A missing byte reads as 0. -/
def addr (pk : Bytes) : Addr := fun i => (tr pk).getD i 0

/-- The inputs of the salt hash `H_salt`: byte strings of at most 64 * 16320 bytes. This bound covers the concatenated
`tr` values of the longest list. -/
def SName : Type := {s : Bytes // s.length ≤ 64 * 16320}

noncomputable instance : Fintype SName := (List.finite_length_le (Fin 256) (64 * 16320)).fintype

/-- The input of `H_salt` for a list of keys: their `tr` values concatenated in index order. The result is cut to 64 *
16320 bytes, so it lies in `SName`. -/
def sName (l : List Bytes) : SName := ⟨(l.flatMap tr).take (64 * 16320), List.length_take_le _ _⟩

/-- Gives coefficient `x` of the ring element that starts at place `o` of the read values `u`, as an integer. The first
element of the matrix starts at `o = 0`, and the second at `o = 4096`. The result is 0 when `x` is 4096 or more, or
when `o + x` passes the end of the 8192 values. -/
def half (u : Vals) (o x : ℕ) : ℤ := if h : x < 4096 ∧ o + x < 8192 then (u ⟨o + x, h.2⟩ : ℕ) else 0

/-- The refusals of `Register` on a list, except Short, which the game tests on the stream. The list refuses if it is
empty, has more than 16320 keys, repeats a key, has a zero weight or a total weight of 2^64 or more, or has two equal
addresses. It also refuses if some key is not 1,952 bytes long. -/
def Refuses (l : Lst) : Prop :=
  l = [] ∨ 16320 < l.length ∨ ¬ (l.map Prod.fst).Nodup ∨
    ((∃ x ∈ l, x.2 = 0) ∨ 2 ^ 64 ≤ (l.map Prod.snd).sum) ∨ ¬ ((l.map Prod.fst).map addr).Nodup ∨
    ∃ x ∈ l, x.1.length ≠ 1952

/-- The fixed functions and data that both forms take as parameters. `gen` and `sign` have the types of key generation
and signing, and no game or bound reads them; `eA` stands for ExpandA, `absent` is the absent key, `root` gives the Merkle
root of a key list with its matrices under a salt, `dig` gives the message digest of a code under salt words, and
`key` and `Ms` give each system its key and its matrices. `e` and `e4` read elements of E_2 and E_4 from their words,
lowest limb first, as `low2` and `low4` state; `rows` says that the system's constraint rows hold on a table of words;
`clear`, `digit` and `bm` give the addresses in that table of an inner proof's digest words, of the digits of its
shard's path and of its bitmap; and `ext` is the extractor. -/
structure Fixed (Nw : ℕ) where
  gen : (Fin 32 → Fin 256) → Bytes × Bytes
  sign : Bytes → Bytes → Bytes → Option Bytes
  eA : Expand
  absent : Bytes
  root : List Bytes → List Vals → Salt → Dig7
  dig : List Word → List W → Dig7
  key : Cls → Dig7
  Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4
  e : Word × Word ≃ E2
  e4 : (Fin 4 → Word) ≃ E4
  low2 : ∀ a b, e (a, b) = of2 a b
  low4 : ∀ v, e4 v = of4 (v 0) (v 1) (v 2) (v 3)
  rows : Cls → (ℕ → K) → Prop
  clear : Cls → ℕ → ℕ → ℕ → ℕ
  (digit bm : Cls → ℕ → ℕ → ℕ)
  ext : Cls → Words Nw → Words Nw → (ℕ → ℕ → K) → Option (ℕ → K)

variable {Nw : ℕ} (F : Fixed Nw)

/-- The natural number `x` as a 64-bit word, reduced modulo 2^64. -/
def wd (x : ℕ) : Word := Fin.ofNat _ x

/-- The header of the key list `l` with matrices `ps` and salt `σ`, as in step 9 of Register. It is the word `suite` + 2^8
u + 2^32 N, the seven words of `F.root`, the salt's words with no bit cleared, and the weights, cut to `Nw` words.
Here u = 1 and the weights are left out exactly if every weight is 1. -/
noncomputable def build (suite : ℕ) (l : Lst) (ps : List Vals) (σ : Salt) : Words Nw :=
  let u := if ∀ x ∈ l, x.2 = 1 then 1 else 0
  ⟨(wd (suite + 2 ^ 8 * u + 2 ^ 32 * l.length) :: List.ofFn (F.root (l.map Prod.fst) ps σ) ++
    (chunks8 (List.ofFn σ)).map BitVec.toFin ++
    if u = 1 then [] else l.map fun x => wd x.2).take Nw, List.length_take_le _ _⟩

/-- The count N of keys in a header, read as the bits from 32 up of word 0. -/
def listSize (com : Words Nw) : ℕ := (com.at 0).val / 2 ^ 32

/-- Salt word `i` as it is used. Word 5 loses its five low bits, which the transcript's counter takes. -/
def cleared (i : ℕ) (w : Word) : Word := if i = 5 then wd (w.val / 32 * 32) else w

/-- The seven salt words of a key list's header. They are words 8 to 14, each passed through `cleared`. -/
def saltOf (com : Words Nw) : List Word := (List.range 7).map fun i => cleared i (com.at (8 + i))

/-- The keys of the list `l` with one matrix for each index. Index i has key i of `l`, and its ring elements a and b are
the first and the second 4,096 values of entry i of `ps`. The absent key is `F.absent`. -/
def roster (l : Lst) (ps : List Vals) : Roster where
  n := l.length
  pk i := (l.map Prod.fst).getD i []
  a i := half (ps.getD i 0) 0
  b i := half (ps.getD i 0) 4096
  absent := F.absent

/-- The bitmap of the set `s` as `m` words. Bit p mod 64 of word floor(p / 64) is set exactly when p lies in `s`, for p
below 64 m. -/
def bitWords (s : Finset ℕ) (m : ℕ) : List Word :=
  (List.range m).map fun i => wd (∑ z ∈ range 64, if 64 * i + z ∈ s then 2 ^ z else 0)

/-- The 64 bits of an element `w` of the field K. Bit `z` is coordinate `z` of `w` in the basis `Fields.β`. -/
noncomputable def bitsOfK (w : K) : BitVec 64 :=
  BitVec.ofNat 64 (∑ z : Fin 64, 2 ^ z.val * (bit β w z).val)

/-- The number NV = MU + MR + 6 of coordinates of a point of the stacked tables for system `b`, as in section 6 of specs/aggregate-proof-system.md. `MU` and `M`
come from the system's parameters. -/
def nv (b : Cls) : ℕ := (pinOf b).MU + (pinOf b).M + 6

/-- The constant CZ of section 8 of specs/aggregate-proof-system.md. It is 21 if `s.ln` is 12, and 19 otherwise. -/
def cz (s : Entries.Shape) : ℕ := if s.ln = 12 then 21 else 19

/-- The accumulator's words in the statement: the coordinates `nv b` - 1 down to 0, then the value, four words each. A
fixed coordinate gives its constant and three zero words, and a free coordinate takes the next four words of `free`.
The value is the four words of `free` from 4 (`cz s` + 23) on. -/
def accWords (b : Cls) (s : Entries.Shape) (free : ℕ → Word) : List Word :=
  let z := zOf (pinOf b).MU (pinOf b).M (cz s)
  ((List.finRange (nv b)).reverse.flatMap fun k => match z k with
    | some c => [wd c.toNat, 0, 0, 0]
    | none => (List.range 4).map fun l => free (4 * #{k' | k < k' ∧ z k' = none} + l)) ++
  (List.range 4).map fun l => free (4 * (cz s + 23) + l)

/-- The statement of the outer relation, as in section 8 of specs/moraine-two-layer.md. Words 0 and 1 are 1 and 65535, words 2 to 8 are
the system's key, words 9 to 15 are words 1 to 7 of the header, words 16 to 22 are the cleared salt words, and words
23 to 31 are zero. The accumulator's words and `payload` follow. -/
def statement (b : Cls) (s : Entries.Shape) (com : Words Nw) (free : ℕ → Word) (payload : List Word) :
    List Word :=
  [1, 65535] ++ List.ofFn (F.key b) ++ (List.range 7).map (fun i => com.at (1 + i)) ++ saltOf com ++
    List.replicate 9 0 ++ accWords b s free ++ payload

/-- The constraint system of `b` on the statement `st`. It takes the layout `pinOf b`, the grinding value `gm` of `b` (0
if `kindOf b` is empty), the matrices `F.Ms b`, and the words of `st` as elements of K. -/
noncomputable def sysOf (b : Cls) (st : List Word) : Sys K E2 E4 :=
  (pinOf b).sys ((kindOf b).elim 0 Kind.gm) (F.Ms b) (st.map fun w => Fields.word w.val)

/-- The test of the accumulator in step 10 of the verifier of aggregates. The statement holds elements of four words from
word 32 on: coordinate k of the point is element `nv b` - 1 - k, and the value is element `nv b`. The extension Tab of
the tables plus the extension of the entries `mt` at that point equals the value. -/
def AccTrue (b : Cls) (st : List Word) (mt : List (ClaimFold.Entry E4)) : Prop :=
  let el i := F.e4 fun l => st.getD (32 + 4 * i + l) 0
  (sysOf F b st).tab (fun k => el (nv b - 1 - k)) +
    entrySum (pinOf b).MU (pinOf b).M mt (fun k => el (nv b - 1 - k)) = el (nv b)

/-- Item 4 of the constraint system. For each i < 2^sl, the table `W` holds word i of `st` at logical address top - 2^sl +
i, and zero past the end of `st`. -/
def Shows (b : Cls) (st : List Word) (W : ℕ → K) : Prop :=
  let ly := (pinOf b).ly
  ∀ i < 2 ^ ly.sl, W (ly.phys (ly.top - 2 ^ ly.sl + i)) = Fields.word (st.getD i 0)

/-- The digest word with indices `k` and `i` of inner proof `c`. It is the 64 bits of the word of `W` at the address
`F.clear b c k i`. -/
noncomputable def clearOf (b : Cls) (W : ℕ → K) (c k i : ℕ) : BitVec 64 :=
  bitsOfK (W (F.clear b c k i))

/-- What a form of the scheme fixes: `Call` is what the verifier's call takes, `Part` what the check parses from the
aggregate, `Names` what a prover names beside the system, the accumulator and the table of words, `suite` the header's
version byte, and `table` lists each system byte with its `lc` (nu + ht), its `ln` (nu) and its count `k` of inner
proofs. `size` counts the statement's words after the accumulator, `steps` holds when the check's own tests pass,
`pairs` gives the accepted pairs, `names` gives the names of a check, `named` states the rules on names, `payload`
gives the statement's words after the accumulator, `mt` the entries of the extension Msg of the message tables, and
`more` the constraints beyond `rows`. `shard` gives each inner proof's shard, `inner` its bitmap, messages and digest
words, and `least` the least inner proof that gives an index a message. -/
structure Form (Nw : ℕ) where
  (Call Part Names : Type)
  suite : ℕ
  table : List (ℕ × ℕ × ℕ × ℕ)
  size : Entries.Shape → ℕ → ℕ
  steps : Entries.Shape → (n k : ℕ) → Call → Part → Prop
  pairs : Entries.Shape → ℕ → Call → Part → List (ℕ × Bytes)
  names : Entries.Shape → Call → Part → Names
  named : Entries.Shape → (n k : ℕ) → Names → Prop
  payload : Entries.Shape → ℕ → Words Nw → Names → List Word
  mt : Entries.Shape → ℕ → Names → List (ClaimFold.Entry E4)
  more : Cls → Entries.Shape → ℕ → List Word → (ℕ → K) → Prop
  shard : Cls → Entries.Shape → ℕ → Names → (ℕ → K) → ℕ → ℕ
  inner : Cls → Entries.Shape → ℕ → Names → (ℕ → K) → ℕ → InnerStmt
  least : Cls → Entries.Shape → ℕ → Names → (ℕ → K) → ℕ → Bytes → ℕ

/-- Every message of a call has at most 207 bytes. For a call with pair lists this holds for the message of each pair, and
for a call with one message it holds for that message. -/
def Short207 : Call → Prop
  | .each pairLists => ∀ pairList ∈ pairLists, ∀ p ∈ pairList, p.2.length ≤ 207
  | .one M => M.length ≤ 207

/-- The pairs that step 11 of the verifier of aggregates returns, as a list. For pair lists it is their concatenation. For
one message it is the union of the indices of the entries c < `k` in rising order, each with that message. -/
noncomputable def pairList (s : Entries.Shape) (k : ℕ) (es : ℕ → Entries.Entry) : Call → List (ℕ × Bytes)
  | .each pairLists => pairLists.flatten
  | .one M => (((range k).biUnion fun c => (es c).indices s).sort (· ≤ ·)).map fun j => (j, M)

/-- The form with the ring digest that takes pair lists or one message, with the twelve system bytes of section 1 of specs/two-layer-variants.md. A check passes
`call.Ok`, the bound of 207 bytes on each message and the tests `Step4` and
`Step5` on its entries (steps 1, 4 and 5 of the verifier, with no test of a need), it names each entry with its
message list, and the payload holds for each inner proof the `lc` - `ln` binary digits of its shard (lowest first),
its bitmap words and its message digest. The accumulator's test takes the message tables, `more` adds no condition,
and `least` is the least inner proof that gives index j the message m (0 if none does). -/
noncomputable def each : Form Nw where
  Call := Call
  Part := ℕ → Entries.Entry
  Names := ℕ → Entries.Entry × MsgList
  suite := 0x77
  table := [(17, 8, 8, 1), (19, 8, 8, 1), (21, 8, 8, 4), (23, 8, 8, 4), (113, 10, 10, 1),
    (115, 10, 10, 1), (117, 10, 10, 4), (119, 10, 10, 4), (25, 14, 12, 1), (27, 14, 12, 1),
    (121, 14, 12, 4), (123, 14, 12, 4)]
  size s k := k * (s.lc - s.ln + 2 ^ s.ln / 64 + 7)
  steps s n k call es := call.Ok n ∧ Short207 call ∧ (∀ c < k, (es c).Step4 s n) ∧ call.Step5 s k es
  pairs s k call es := pairList s k es call
  names s call es c := (es c, call.msgList s (es c))
  named s n k x := ∀ c < k, (x c).1.Step4 s n ∧ (x c).2.length = #(x c).1.bm ∧
    ∀ M ∈ (x c).2, M.length ≤ 207
  payload s k com x := (List.range k).flatMap fun c =>
    (List.range (s.lc - s.ln)).map (fun l => wd ((x c).1.t.testBit l).toNat) ++
      bitWords (x c).1.bm (2 ^ s.ln / 64) ++ List.ofFn (F.dig (saltOf com) (code (x c).2))
  mt s k x := mtEntries s.ln k fun c => MessageClaim.word (x c).2
  more _ _ _ _ _ := True
  shard _ _ _ x _ c := (x c).1.t
  inner b _ _ x W c := ⟨0, (x c).1.bm, gives (x c).2 (x c).1.bm, clearOf F b W c⟩
  least _ s k x _ j m :=
    sInf {c | c < k ∧ j ∈ (x c).1.indices s ∧ gives (x c).2 (x c).1.bm (s.offset j) = m}

/-- The parts of the table `W` that the form `wide` reads. They are the count `k` of inner proofs and, for each inner
proof, the digits of its shard, its bitmap words and its digest words. -/
noncomputable def witOf (b : Cls) (k : ℕ) (W : ℕ → K) : Wit K :=
  ⟨k, fun c l => W (F.digit b c l), fun c i => W (F.bm b c i), clearOf F b W⟩

/-- The form that takes one message of at most 207 bytes and one non-empty set of indices below n, with twelve system
bytes of its own and no message table. The payload is the bitmap of the places of these indices, in 2^lc / 64 words,
then the message's words. The shards and bitmaps of the inner proofs come from the table, and `more` asks that the
digits are Boolean and that these parts agree with the statement's words after the accumulator. -/
noncomputable def wide : Form Nw where
  Call := Bytes
  Part := Finset ℕ
  Names := Finset ℕ × Bytes
  suite := 0x75
  table := [(185, 8, 8, 1), (187, 8, 8, 1), (189, 8, 8, 4), (191, 8, 8, 4), (231, 10, 10, 1),
    (233, 10, 10, 1), (235, 10, 10, 4), (237, 10, 10, 4), (247, 14, 12, 1), (249, 14, 12, 1),
    (251, 14, 12, 4), (253, 14, 12, 4)]
  size s _ := 2 ^ s.lc / 64 + 27
  steps _ n _ M b := M.length ≤ 207 ∧ b ⊆ range n ∧ b.Nonempty
  pairs _ _ M b := (b.sort (· ≤ ·)).map fun j => (j, M)
  names s M b := (b.image s.place, M)
  named _ _ _ x := x.2.length ≤ 207
  payload s _ _ x := bitWords x.1 (2 ^ s.lc / 64) ++ (selWords x.2).map BitVec.toFin
  mt _ _ _ := []
  more b s k st W := (witOf F b k W).Boolean s ∧
    (witOf F b k W).W3 β s fun i => Fields.word (st.getD (36 + 4 * nv b + i) 0)
  shard b s k _ W := (witOf F b k W).t s
  inner b s k x W := (witOf F b k W).inner β s 0 x.2
  least b s k _ W j _ := (witOf F b k W).least β s (s.place j)

variable (X : Form Nw)

/-- The size class (lc, ln) that the system byte `b` names in the table of `X`. It is (0, 0) if the table does not list
`b`. -/
def Form.shape (b : Cls) : Entries.Shape := ((X.table.lookup b.val).map fun x => ⟨x.1, x.2.1⟩).getD ⟨0, 0⟩
/-- The count of inner proofs that the system byte `b` names in the form's table. It is 0 if the table does not list `b`. -/
def Form.k (b : Cls) : ℕ := ((X.table.lookup b.val).map fun x => x.2.2).getD 0

/-- The system `b` serves a list of `n` keys. The form's table lists `b`, its size class is `classOf n`, and `n` lies
between 1 and 16,320. -/
def Form.Serves (b : Cls) (n : ℕ) : Prop :=
  X.table.lookup b.val ≠ none ∧ X.shape b = classOf n ∧ 1 ≤ n ∧ n ≤ 16320

/-- The length in words of a statement of system `b`. It is 36 + 4 `nv b` plus the size of the payload, or 1 if the form's
table does not list `b`. -/
def Form.len (b : Cls) : ℕ :=
  if X.table.lookup b.val = none then 1 else 36 + 4 * nv b + X.size (X.shape b) (X.k b)

/-- How the outer verifier reads words. It is `wordBuild` at the maps `F.e` and `F.e4` from words to field elements, the
matrices `F.Ms` and the statement lengths `X.len`. -/
noncomputable abbrev reading := wordBuild Nw F.e F.e4 F.Ms X.len
/-- The game of the outer proof on the inputs of the outer hash. It takes the same data as `reading`, the checks of
`reading`, and the code's points `Fields.cm`. -/
noncomputable abbrev oracle :=
  game (wordGame Nw F.e F.e4 F.Ms X.len) (reading F X).check cm

/-- What the extractor's output gives the reduction. `cls` is the system byte, `nm` the names of the form, `acc` the
accumulator's free words, and `W` the table of words of the system. -/
structure Bundle where
  cls : Cls
  nm : X.Names
  acc : ℕ → Word
  W : ℕ → K

/-- The statement of system `b` for the header `com`, the names `nm` and the accumulator's free words `acc`. The form
supplies the size class and the payload. -/
def stmtFor (com : Words Nw) (b : Cls) (nm : X.Names) (acc : ℕ → Word) : List Word :=
  statement F b (X.shape b) com acc (X.payload (X.shape b) (X.k b) com nm)

/-- The bundle `y` passes under the header `com`. Its system serves the header's count of keys, its names meet the form's
rules, and its table holds the statement built from `com` and `y`. The table meets `F.rows` and `X.more`, and the
accumulator passes its test with the form's entries `X.mt`. -/
def Passes (com : Words Nw) (y : Bundle X) : Prop :=
  let s := X.shape y.cls
  let k := X.k y.cls
  let st := stmtFor F X com y.cls y.nm y.acc
  X.Serves y.cls (listSize com) ∧ X.named s (listSize com) k y.nm ∧ Shows y.cls st y.W ∧
    F.rows y.cls y.W ∧ X.more y.cls s k st y.W ∧ AccTrue F y.cls st (X.mt s k y.nm)

variable {X}

/-- The data of inner proof `c` of the bundle, as the form reads them from the names and the table. -/
noncomputable def Bundle.inner (y : Bundle X) (c : ℕ) : InnerStmt :=
  X.inner y.cls (X.shape y.cls) (X.k y.cls) y.nm y.W c
/-- The key table of the shard of inner proof `c`. It comes from the call's list `l` and matrices `ps`, and not from a
commitment in the table. The form gives the shard's number. -/
noncomputable def Bundle.reg (y : Bundle X) (l : Lst) (ps : List Vals) (c : ℕ) : Shard :=
  (roster F l ps).reg (X.shape y.cls) (X.shard y.cls (X.shape y.cls) (X.k y.cls) y.nm y.W c)

variable (X)

/-- What the adversary hands to a check. `com` is the header's words, `call` is the form's call with its messages, and
`bytes` is the aggregate. There is no need among the inputs, since a need only adds refusals. -/
structure Given where
  com : Words Nw
  call : X.Call
  bytes : Bytes

/-- What a check holds at its end, beside its input. `part` and `acc` are the form's part and the accumulator's free words
that it parsed, and `run` is the run of the outer proof that it parsed. `log` records its own calls of the outer hash
with their values. -/
structure Seen extends Given X where
  part : X.Part
  acc : ℕ → Word
  run : Compile.Run (sorts (wordSorts Nw) K)
  log : DB (Compile.Cell (sorts (wordSorts Nw) K)) (Fin 110 → Word)

variable {X}

/-- The system byte of a check, read from the chain of rounds of its run. -/
def Seen.cls (a : Seen X) : Cls := a.run.chain.cls
/-- The names that the form derives from the check's call and its parsed part. -/
def Seen.nm (a : Seen X) : X.Names := X.names (X.shape a.cls) a.call a.part
/-- The statement that the check builds from its header, system byte, names and accumulator words. -/
def Seen.stmt (a : Seen X) : List Word := stmtFor F X a.com a.cls a.nm a.acc

variable (X)

/-- The check accepts under the identifier `id`. The log holds a value for the identifier call on the header whose `cv`
part equals that of `id`, the system serves the count of keys, the form's steps pass, and the run names the same
header and holds the built statement in its first message. The outer verifier accepts the run on the log and the
accumulator passes its test, while other refusals are left out, which only widens the game. -/
def Tested (id : Fin 110 → Word) (a : Seen X) : Prop :=
  let s := X.shape a.cls
  let n := listSize a.com
  (∃ u, a.log (.keys a.com) = some u ∧ (oracle F X).cv u = (oracle F X).cv id) ∧
    X.Serves a.cls n ∧ X.steps s n (X.k a.cls) a.call a.part ∧ a.run.list = a.com ∧
    stmtOf Nw (X.len a.cls) a.run.chain.start.msg = (a.stmt F).map (fun w => Fields.word w.val) ∧
    (oracle F X).Accepted a.log a.run ∧ AccTrue F a.cls (a.stmt F) (X.mt s (X.k a.cls) a.nm)

/-- The word of level 0 that the extractor reads, as a function of row and column. It takes the rows of tree 1 that the
record `L` of hash calls gives from the start of the check's chain of rounds, and reads them as the check of that
system does. -/
noncomputable def firstWord (a : Seen X)
    (L : DB (Compile.Cell (sorts (wordSorts Nw) K)) (Fin 110 → Word)) : ℕ → ℕ → K :=
  fun x => ((reading F X).check a.cls).first (((oracle F X).flat L a.run.chain.start).words 1 (leaf x))

/-- Fidelity of the circuit, as far as the theorem uses it. It speaks of each system byte in the form's table and each
statement built from a header, names and accumulator words. Every witness of the constraint system on that statement
meets `F.rows` and `X.more`. -/
def Fid : Prop :=
  ∀ com b nm acc w, X.table.lookup b.val ≠ none →
    let st := stmtFor F X com b nm acc
    (sysOf F b st).Witness w → F.rows b w ∧ X.more b (X.shape b) (X.k b) st w

/-- The extractor is correct at level 0 of each system with parameters. Let `f` be zero on all columns from `(pinOf
b).cols` on, and let the list of candidate witnesses for `f` hold a witness of the system read from the header `l` and
the first message `m`. Then `F.ext` returns a witness of that system. -/
def ExtOk : Prop :=
  ∀ b l m f, ∀ kd ∈ kindOf b, ∀ lv ∈ kd.levels.head?,
    (∀ x t, (pinOf b).cols ≤ t → f x t = 0) →
    (∃ w ∈ Candidates cm kd.mu lv f, ((reading F X).sys b l m).Witness w) →
    ∃ w ∈ F.ext b l m f, ((reading F X).sys b l m).Witness w

/-- An interpolation step for the extractor's list decoding. For each system, each number `mu` of witness variables and
each level, it maps the values at the level's rows to a polynomial in two variables over K. The factors of that
polynomial give the candidate codewords. -/
abbrev Solver : Type := Cls → ∀ (mu : ℕ) (l : Lv),
  (Fin (rowsOf mu l) → K) → Polynomial (Polynomial K)

/-- The solver serves at level 0 of each system with parameters. There are counts `m`, `B` and `M` with M <= m (A - 1),
where A is the level's agreement. At these counts the solver solves the interpolation problem `Decoder.Solves` on the
code's points with the level's degree bound. -/
def Solver.Ok (sol : Solver) : Prop :=
  ∀ b, ∀ kd ∈ kindOf b, ∀ lv ∈ kd.levels.head?, ∃ m B M, M ≤ m * (lv.A - 1) ∧
    Solves (fun x : Fin (rowsOf kd.mu lv) => cm x) (degOf kd.mu lv) m B M
      (sol b kd.mu lv)

/-- The data `F` with `rows` and `ext` fixed. `rows` says that the table is zero from top on and meets items 1 to 3 of the
constraint system and the condition `Keccak.Item5` on the banks, at the system's own matrices. `ext` is the list
decoder `Decoder.extGS` at level 0 with the solver `sol`, and it returns nothing for a byte with no parameters or no
level. -/
noncomputable def pinned (sol : Solver) : Fixed Nw :=
  { F with
    rows := fun b w => let S := sysOf F b []
      (∀ y, S.ly.top ≤ y → w (S.ly.phys y) = 0) ∧ S.Items12 w ∧
        (∀ x < 2 ^ S.ly.m, S.MW w 3 x = 0) ∧ Keccak.Item5 S.β S.ly w
    ext := fun b l m f => (kindOf b).bind fun kd => kd.levels.head?.map fun lv =>
      extGS cm kd.mu lv (sol b kd.mu lv) ((reading F X).sys b l m).Witness f }

/-- A check reads from a header the words that `build` wrote. The hypotheses are that `Nw` is at least 16,335, the version
byte is below 2^8, and the list is not refused. Then the header gives back the count of keys, words 1 to 7 are
`F.root`, and the salt words read are the cleared words of the salt. The header has 15 words if every weight is 1, and
otherwise 15 plus the count of keys, so no word is cut. -/
def BuildStmt : Prop :=
  ∀ (Nw : ℕ) (F : Fixed Nw) (suite : ℕ) (l : Lst) (ps : List Vals) (σ : Salt),
    16335 ≤ Nw → suite < 2 ^ 8 → ¬ Refuses l →
    let com := build F suite l ps σ
    listSize com = l.length ∧ (∀ i : Fin 7, com.at (1 + i) = F.root (l.map Prod.fst) ps σ i) ∧
      saltOf com = ((chunks8 (List.ofFn σ)).map BitVec.toFin).mapIdx cleared ∧
      com.1.length = 15 + if ∀ x ∈ l, x.2 = 1 then 0 else l.length

end Aggregate.Iop.KeyLists
