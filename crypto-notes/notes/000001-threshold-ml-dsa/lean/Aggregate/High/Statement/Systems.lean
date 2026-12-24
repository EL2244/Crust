import Aggregate.Inner.Statement.Relation
import Aggregate.More.Statement.Scalar
import Aggregate.Outer.Statement.Bytes
import Aggregate.Statement.Inner
import Aggregate.Statement.Shown
import Aggregate.Statement.Streams
open Aggregate.Iop.KeyLists

/-!
# Two-layer Moraine near category 3: statement, relation and scheme

A list has at most 1,024 keys and a drawn salt. One inner proof covers the signers of one message, and the statement of
the outer proof shows the high bits of its digest. This file parses an aggregate, builds the statement of the outer
circuit and writes the scheme as a Form, for any verifier of the outer proof. The hash to pairs of polynomials is a
uniform table of 2^64 streams.
-/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr Salt Vals Dig7 addr wd saltOf bitWords Refuses)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)
open Fips204 (real Bound expandA ml65 pkDecode)

/-! ## Systems and statements -/

/-- The parts that the theorems on the outer proof leave free: the root that registration computes, and the key and the
matrices of each system. -/
structure Fixed where
  root : List Bytes → List Vals → KeyLists.Salt → Dig7
  key : Cls → Dig7
  Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4

/-- The four systems by byte, each with log2 of the places of its lists. -/
def systems : List (ℕ × ℕ × More.Pinned) := List.zip [61, 63, 93, 95] (List.zip [8, 8, 10, 10] More.highs)
/-- log2 of the places for a list of `n` keys. -/
def places (n : ℕ) : ℕ := if n ≤ 256 then 8 else 10

/-- A statement: the registered commitment to the key list, the commitment that the check is shown beside the identifier,
the message and the aggregate's bytes. The check reads all counts from the shown commitment. -/
structure Claim where
  com : Words Nw
  shown : Words Nw
  msg : Bytes
  bytes : Bytes

/-- The digest in the blocks `B` of the spare slots. Coefficient `16 u + k` comes from slot `k`. -/
def valueOf (B : ℕ → ℕ → BitVec 64) : Value (shown 1024) := .of fun t _ => .of fun v =>
  (t.elim (fun _ => Decode.c1) (fun _ => Decode.c2) (B (v.val % 16)) (v.val / 16) : ℤ)

variable (F : Fixed)
namespace Claim
variable (x : Claim)
/-- The first byte names the system, and a bitmap of the signers follows. -/
def cls : Cls := x.bytes.headD 0
@[inherit_doc cls]
def signers : Finset ℕ :=
  {j ∈ range (8 * ((listSize x.shown + 7) / 8)) | (x.bytes.getD (1 + j / 8) 0).val.testBit (j % 8)}
/-- The words after the bitmap: 2,064 of the digest, 172 of the accumulated claim, and the proof. -/
def words : List Word := wordsOf (x.bytes.drop (1 + (listSize x.shown + 7) / 8))
@[inherit_doc words] def digestWords : List Word := x.words.take 2064
@[inherit_doc words] def proof : List Word := x.words.drop 2236
/-- The accumulated claim with its fixed coordinates: the point from the highest coordinate down, then the value. -/
def acc (y : More.Pinned) : List Word :=
  let z := ClaimFold.zOf y.MU y.M 19
  let free i := x.words.getD (2064 + i) 0
  ((List.finRange (y.MU + y.M + 6)).reverse.flatMap fun k => match z k with
    | some c => [wd c.toNat, 0, 0, 0]
    | none => (List.range 4).map fun l => free (4 * #{k' | k < k' ∧ z k' = none} + l)) ++
  (List.range 4).map fun l => free (168 + l)
/-- The statement of the circuit. -/
def statement (y : More.Pinned) : List Word :=
  [1, 65535] ++ List.ofFn (F.key x.cls) ++ (List.range 7).map (fun i => x.shown.at (1 + i)) ++ saltOf x.shown ++
    List.replicate 9 0 ++ x.acc y ++ bitWords x.signers (2 ^ places (listSize x.shown) / 64) ++
    (MessageClaim.selWords x.msg).map BitVec.toFin ++ x.digestWords
/-- The constraint system on that statement. The circuit is table 0. -/
def system (y : More.Pinned) : More.System K E4 :=
  y.system 0 (F.Ms x.cls) ((x.statement F y).map fun w => Fields.word w.val)
/-- The tables take the accumulated value at the accumulated point. The sum runs over all tables here. The code sums over
those that have weight at such a point, and tests this evaluator at its first use. -/
def AccTrue (y : More.Pinned) : Prop :=
  let el i := e4 fun l => (x.acc y).getD (4 * i + l) 0
  let nv := y.MU + y.M + 6
  (x.system F y).sys.tab (fun k => el (nv - 1 - k)) = el nv
/-- The tests on sizes: the system serves the list, there are signers, all in the list, the message is short,
and the digest and the accumulated claim are whole. -/
def Fits (ln : ℕ) : Prop :=
  let n := listSize x.shown
  1 ≤ n ∧ n ≤ 1024 ∧ ln = places n ∧ x.signers.Nonempty ∧ x.signers ⊆ range n ∧
    x.msg.length ≤ 207 ∧ 2236 ≤ x.words.length
/-- The planes of spare slot `k` that the digest's words show, with all other planes zero. -/
def block (k i : ℕ) : BitVec 64 := .ofFin <|
  if 144 ≤ i ∧ i < 240 then x.digestWords.getD (96 * k + (i - 144)) 0
  else if 352 ≤ i ∧ i < 400 ∧ k < 11 then x.digestWords.getD (1536 + 48 * k + (i - 352)) 0 else 0
/-- The digest. -/
def value : Value (Digest.Family.shown 1024) := valueOf x.block
end Claim

/-- The shown commitment is the registered one, the sizes fit, the words meet the circuit's constraints on the statement,
and the accumulated claim is true. -/
def Relation (x : Claim) (w : ℕ → K) : Prop := x.shown = x.com ∧
  ∃ y ∈ systems.lookup x.cls.val, x.Fits y.1 ∧ (x.system F y.2).sys.Witness w ∧ x.AccTrue F y.2

/-- A verifier of the outer proof with its extractor. The proof is part of the aggregate's bytes. -/
structure Engine where
  (In Out : Type) [finite : Fintype Out] [inhabited : Nonempty Out]
  verify : Claim → Common.Prog In (fun _ => Out) Prop
  extract : (In → Option Out) → Claim → ℕ → K
attribute [instance] Engine.finite Engine.inhabited
@[inherit_doc Engine]
abbrev Engine.system (E : Engine) : ProofSystem Claim :=
  ⟨E.In, E.Out, ℕ → K, Unit, Relation F, fun x _ => E.verify x, fun R x _ => E.extract R x⟩

/-! ## The scheme -/

/-- The streams that give pairs of polynomials, the digest on them, and a table of streams by address. -/
def source : Streams.Source (KeyMatrix (shown 1024)) := Streams.pairs 1024
@[inherit_doc source] abbrev digest : DigestScheme Addr := Streams.digest source Addr
@[inherit_doc source] abbrev Table : Type := Addr → source.X
/-- The values of a pair as registration reads them. -/
def values (G : KeyMatrix (shown 1024)) : Vals := fun r =>
  .ofNat _ (G (if r.val < 4096 then .inl 0 else .inr 0) 0 (.ofNat _ r.val)).val
/-- The keys of a list of keys with weights, key `j`, and the values of the keys' pairs. -/
def keys (l : Lst) : List Bytes := l.map Prod.fst
@[inherit_doc keys] def key (l : Lst) (j : ℕ) : Bytes := (keys l).getD j []
@[inherit_doc keys] def pairs (T : Table) (l : Lst) : List Vals := (keys l).map fun pk => values (Streams.matrices source T (addr pk))
/-- The commitment: a word with the version, the count of keys and a flag for unit weights, the root, the salt and the
weights. -/
def build (T : Table) (l : Lst) (σ : KeyLists.Salt) : Words Nw :=
  let u := if ∀ x ∈ l, x.2 = 1 then 1 else 0
  cut (wd (0x6b + 2 ^ 8 * u + 2 ^ 32 * l.length) :: List.ofFn (F.root (keys l) (pairs T l) σ) ++
    wordsOf (List.ofFn σ) ++ if u = 1 then [] else l.map fun x => wd x.2)
/-- Registration takes the list: it passes the tests on length, weights and addresses, each address has a pair, and
ExpandA ends on each key. -/
def Taken (T : Table) (l : Lst) : Prop := ¬ Refuses l ∧ l.length ≤ 1024 ∧ ∀ pk ∈ keys l,
  (source.read (T (addr pk))).isSome ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome

/-- A key list with weights and its salt, which name the identifier that the verifier holds. Then what the verifier is
handed: a commitment, the message and the aggregate's bytes. -/
structure Sub where
  list : Lst
  salt : KeyLists.Salt
  shown : Words Nw
  msg : Bytes
  bytes : Bytes
/-- The statement of the outer proof, and the part of it that reads no table. -/
def Sub.claim (o : Sub) (T : Table) : Claim := ⟨build F T o.list o.salt, o.shown, o.msg, o.bytes⟩
@[inherit_doc Sub.claim] def Sub.seen (o : Sub) : Claim := ⟨o.shown, o.shown, o.msg, o.bytes⟩

/-- The scheme. Registration draws a salt for a list of keys with weights. -/
def form (E : Engine) (b : Bound) : Form (mldsa65 real b) digest where
  Stmt := Claim
  Sub := Sub
  List' := Lst
  Salt := KeyLists.Salt
  proof := E.system F
  hashed _ := False
  admitted T lists o := (o.list, o.salt) ∈ lists ∧ Taken T o.list
  stmt T _ o := o.claim F T
  asserts o := (o.seen.signers.sort (· ≤ ·)).map fun j => (key o.list j, o.msg)
  place _ e := addr e.1
  cover o _ := o.seen.signers.image fun j => addr (key o.list j)
  digest o _ _ := o.seen.value
  unpack pk M Y := signatureOf real pk M (spread (limit := 1024) Y)

end Aggregate.High
