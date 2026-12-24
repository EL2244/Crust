import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
import Aggregate.More.Statement.Outer
import Aggregate.RingForm.Statement.Digest
import Aggregate.Statement.Streams
import Aggregate.Unregistered.Statement.Key.Link
import Aggregate.Unregistered.Statement.Key.Order

/-!
# The aggregate for unregistered keys: the scheme and its bound

The verifier holds keys and messages. Each inner proof covers a list of up to 1,008 of them, and position `i` of a list takes
pair `i` of one table of ring elements. This file parses an aggregate, builds the statement of the outer circuit, writes
the scheme as a Form and states its bound.

The table is a common random string of 1,008 streams, drawn after the adversary's program is fixed. The adversary loses
where a stream is short, so a drawn table adds that chance: at most 1,008 * 2^-240 (`Streams.Seldom`), and 2^-238 by a
computation. The bound holds at each value of the table's salt, which enters the free parts alone. The build fixes one
value, and a drawn salt gives the mean of these bounds, with one reduction for each value. Nothing is stated against
advice on the table. The
salts of the lists and the identifier are values of one further random oracle, which the game serves as registration
and does not count, so the steering of salts toward advice lies outside. The tests on lengths, on spare bits and on the count of blocks are left out, and messages are any
strings, which only helps the adversary. That honest aggregates pass is not proved, and runs on the code's cases, not a
theorem, tie this parser to the code.

The bound ends at three assumptions. Ring-LWE has degree 4,096, modulus 8380417 * 8257537, a secret from CBD_1, errors from
CBD_6 and 1,008 samples. EUF-CMA is that of ML-DSA-65, for internal signing on all strings. The inner game has no
reduction. The reductions guess the position, so each term is paid 1,008 times, and the forgers also guess the key.
Each reduction runs the list decoder once (under 2^95 gates by `More.Decoder`) and commits to the table (under 2^26 permutations). With the
salting `shown` it also draws the whole salt function, so the terms there bound nothing, and `Readers` has the form with
counted reads. Section 2 of specs/unregistered-keys.md fixes the table, and short advice on a fixed table forges under all keys by Proposition 8.3 of
proofs/aggregate-precomputation.md, a sketch for a uniform inner hash, with the
model code/calc/security/recursion-table-row.py. The
outer hash, the salt hash and the streams are one SHA-512 under three sets of labels, read as independent functions.
-/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (wd cleared bitsOfK)
open Aggregate.Iop.Mod.Compiled (kindOf pinOf)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)
open Fips204 (real Bound)
open Aggregate.Circuit.Unregistered (rowOf rowWords sortKey placesOf Covers)

/-! ## Systems, records and submissions -/

/-- The positions of a list, the digest on the table of streams, and seven words. -/
abbrev Place : Type := Fin 1008
@[inherit_doc Place] abbrev digest : DigestScheme Place := Streams.digest (Streams.pairs 1008) Place
@[inherit_doc Place] abbrev Seven : Type := Fin 7 → Word

/-- The ten systems by byte, each with log2 of the slots of an inner proof and the count of inner proofs. -/
def systems : List (ℕ × ℕ × ℕ) :=
  [(109, 6, 1), (111, 6, 1), (13, 8, 1), (15, 8, 1), (29, 8, 4), (31, 8, 4), (141, 10, 1), (143, 10, 1), (169, 10, 4),
    (171, 10, 4)]
@[inherit_doc systems] def slots (b : Cls) : ℕ := ((systems.lookup b.val).map Prod.fst).getD 0
@[inherit_doc systems] def proofs (b : Cls) : ℕ := ((systems.lookup b.val).map Prod.snd).getD 0
/-- The coordinates of the accumulated claim, those of its columns that are free, and the length of the statement. -/
def vars (b : Cls) : ℕ := (pinOf More.pinned b).MU + (pinOf More.pinned b).M + 6
@[inherit_doc vars] def free (b : Cls) : ℕ := if slots b = 10 then 21 else 20
@[inherit_doc vars] def len (b : Cls) : ℕ := if systems.lookup b.val = none then 1 else 36 + 4 * vars b + 23 * proofs b

/-- The parts that the bound leaves free: the key and the matrices of each system, the commitment to the table for each
count of slots, the digest of a list of records under a salt, and the places of the digest's words in the witness. -/
structure Fixed where
  key : Cls → Seven
  Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4
  top : ℕ → digest.Table → Seven
  dig : List Word → List (Bytes × Bytes) → Seven
  clear : Cls → ℕ → ℕ → ℕ

/-- The record of a key with a message: the key and the message representative. -/
def record (e : Bytes × Bytes) : Bytes × Bytes := (e.1, real.h (real.h e.1 64 ++ e.2) 64)
/-- Seven words of a value of the salt hash, with five bits cleared. -/
def salted (v : Fin 8 → Word) : List Word := (List.range 7).map fun i => cleared i (v (.ofNat _ i))
/-- The value of the table of records at the powers of `z`. -/
def recordsAt (n : ℕ) (l : List (Bytes × Bytes)) (z : E4) : E4 :=
  Circuit.Unregistered.pt (algebraMap K E4 Circuit.xK) n (l.map fun r => rowOf r.1 r.2) (fun i => z ^ 2 ^ (13 + i)) fun i => z ^ 2 ^ i

/-- The input of the salt hash for a list: the hashes of its keys. -/
def nameOf (l : List (Bytes × Bytes)) : Bool × Words Nw := (false, cut (wordsOf (l.flatMap fun e => real.h e.1 64)))

/-- The keys with their messages, the values of the salt hash for each list and for the identifier, and the bytes of the
aggregate before its proof. -/
structure Sub where
  entries : List (Bytes × Bytes)
  salt : ℕ → Fin 8 → Word
  id : Fin 8 → Word
  bytes : Bytes

variable (F : Fixed)
namespace Sub
variable (o : Sub)
/-- The first byte names the system. A bitmap for each inner proof follows, then the points and the accumulated claim. -/
def cls : Cls := o.bytes.headD 0
@[inherit_doc cls]
def bit (c i : ℕ) : Bool := (o.bytes.getD (1 + c * ((o.entries.length + 7) / 8) + i / 8) 0).val.testBit (i % 8)
@[inherit_doc cls] def words : List Word := wordsOf (o.bytes.drop (1 + proofs o.cls * ((o.entries.length + 7) / 8)))
@[inherit_doc cls] def point (c : ℕ) (l : Fin 4) : Word := o.words.getD (4 * c + l) 0
/-- The entries in the order of their records, and those that inner proof `c` covers. -/
def sorted : List (Bytes × Bytes) :=
  let key e := sortKey (rowWords (record e).1 (record e).2)
  o.entries.mergeSort fun e e' => key e ≤ key e'
@[inherit_doc sorted]
def list (c : ℕ) : List (Bytes × Bytes) := (placesOf o.entries.length (o.bit c)).map (o.sorted.getD · ([], []))
/-- The accumulated claim with its fixed coordinates: the point from the highest coordinate down, then the value. -/
def acc : List Word :=
  let p := pinOf More.pinned o.cls
  let z := ClaimFold.zOf p.MU p.M (free o.cls)
  let word i := o.words.getD (4 * proofs o.cls + i) 0
  ((List.finRange (vars o.cls)).reverse.flatMap fun k => match z k with
    | some c => [wd c.toNat, 0, 0, 0]
    | none => (List.range 4).map fun l => word (4 * #{k' | k < k' ∧ z k' = none} + l)) ++
  (List.range 4).map fun l => word (4 * (free o.cls + 23) + l)
/-- What inner proof `c` shows: its count of slots, the digest of its records, its salt, its point and the value there. -/
def shows (c : ℕ) : List Word :=
  let l := (o.list c).map record
  wd (16 + l.length) :: List.ofFn (F.dig (salted (o.salt c)) l) ++ salted (o.salt c) ++ List.ofFn (o.point c) ++
    List.ofFn (e4.symm (recordsAt (slots o.cls) l (e4 (o.point c))))
/-- The statement of the outer proof. -/
def claim (T : digest.Table) : More.Claim :=
  ⟨o.id, o.cls, [1, 65535] ++ List.ofFn (F.key o.cls) ++ List.ofFn (F.top (slots o.cls) T) ++ salted o.id ++
    List.replicate 9 0 ++ o.acc ++ (List.range (proofs o.cls)).flatMap (o.shows F)⟩
/-- The tests of the check: 1 to 4,032 keys of 1,952 bytes, a known system, lists that fit and cover all entries, and a
true accumulated claim. -/
def Passes : Prop :=
  1 ≤ o.entries.length ∧ o.entries.length ≤ 4032 ∧ (∀ e ∈ o.entries, e.1.length = 1952) ∧
    systems.lookup o.cls.val ≠ none ∧ Covers (slots o.cls) (proofs o.cls) o.entries.length o.bit ∧
    ∀ kd ∈ kindOf More.pinned o.cls, let el i := e4 fun l => o.acc.getD (4 * i + l) 0
      (More.Claim.sys F.Ms ⟨o.id, o.cls, []⟩ kd).tab (fun k => el (vars o.cls - 1 - k)) = el (vars o.cls)
/-- The first inner proof that covers the entry `e`, and the first position of `e` in its list. -/
def leaf (e : Bytes × Bytes) : ℕ := sInf {c | c < proofs o.cls ∧ e ∈ o.list c}
@[inherit_doc leaf] def position (e : Bytes × Bytes) : Place := .ofNat _ ((o.list (o.leaf e)).idxOf e)
/-- The input of the salt hash for the identifier: the salts of all lists. -/
def idName : Bool × Words Nw :=
  (true, cut ((List.range (proofs o.cls)).flatMap fun c => (List.ofFn (o.salt c)).take 7))
/-- The salts and the identifier are the values that `given` allows. -/
def Salted (given : Bool × Words Nw → (Fin 8 → Word) → Prop) : Prop :=
  (∀ c < proofs o.cls, given (nameOf (o.list c)) (o.salt c)) ∧ given o.idName o.id
end Sub

/-! ## The scheme -/

/-- How the salt hash is served. `asked` reads the record of calls, and `fits` the value of the set-up. -/
structure Salting where
  (List' Value : Type) [finite : Fintype Value] [inhabited : Nonempty Value]
  asked : List (List' × Value) → Bool × Words Nw → (Fin 8 → Word) → Prop
  fits : Value → Bool × Words Nw → (Fin 8 → Word) → Prop
/-- A random oracle answers each call. -/
def onRequest : Salting :=
  { List' := Bool × Words Nw, Value := Fin 8 → Word, asked calls x v := (x, v) ∈ calls, fits _ _ _ := True }
instance : Fintype (Words Nw) := (List.finite_length_le Word Nw).fintype
/-- The whole function is drawn after the table and shown to all. This serves calls in superposition. -/
def shown : Salting :=
  { List' := Empty, Value := Bool × Words Nw → Fin 8 → Word, asked _ _ _ := True, fits f x v := v = f x }

/-- The scheme. The set-up needs a pair in each stream. Salts that do not fit leave a statement that names no system. -/
def form (b : Bound) (S : Salting) : Form (mldsa65 real b) digest where
  Stmt := More.Claim
  Sub := Sub
  List' := S.List'
  Salt := S.Value
  finite := S.finite
  inhabited := S.inhabited
  proof := More.system F.Ms len
  hashed _ := True
  admitted T calls o := (∀ x, ((Streams.pairs 1008).read (T x)).isSome) ∧ o.Salted (S.asked calls) ∧ o.Passes F
  stmt T s₀ o := if o.Salted (S.fits s₀) then o.claim F T else { o.claim F T with cls := 0 }
  asserts := Sub.entries
  place := Sub.position
  cover o e := {i | i.val < (o.list (o.leaf e)).length}
  digest o w e := Ring.read fun k x => (Fidelity.Top.clearAt k x).elim 0 fun i => bitsOfK (w (F.clear o.cls (o.leaf e) i))
  unpack pk M Y := signatureOf real pk M (spread (limit := 1008) Y)

/-- **The bound.** A classical adversary against `U` honest keys that calls the outer hash `n` times wins with at most the
extraction error and, for each position, one advantage against ring-LWE, one against EUF-CMA for each key, and one in the
inner game. The extraction error is 2^-78 at n = 2^64 and about 1/2 at n = 2^128. -/
def Headline : Prop := ∀ F b S U n (A : (form F b S).Adversary U), Hashes A n →
  advantage A.machine ≤ (n + 1701) / 2 ^ 142 + (n + 1701) ^ 2 / 2 ^ 257 + ∑ i : Place,
    (Streams.lweOf (Streams.pairs 1008) (tester A.machine (fun _ => i) ⊤ (form F b S).proof.rel) +
      ∑ u, (mldsa65 real b).euf .closed (forger A.machine (fun _ => i) ⊤ u) + Form.inner (player A.machine (fun _ => i) ⊤))

/-- **The same for quantum adversaries,** with `q` calls of the outer hash in superposition in `d` layers and `n` classical
calls. The reductions run the adversary beside a compressed oracle, and `Readers` names them as quantum programs. Only
`shown` covers calls of the salt hash in superposition, and its inner game is another assumption. The first term says
nothing from `q · min d q = 2^141` on, and from q = 2^125.2 on at d = 1. -/
def HeadlineQuantum : Prop := ∀ F b S U W [Fintype W] N, let G := form F b S
  ∀ [Fintype G.proof.In] [AddCommGroup G.proof.Out] (A : Quantum.Adversary G U W N) q d n (a e : ℝ), 0 < a → 0 < e →
    A.Meets q d n → let M := A.machine (More.keyed F.Ms len).extract
    advantage A.shadow.machine ≤
      Chains.yFR { CompileOuter.nums 241 with nb := 201326590 } q d (n + 1701) ((n + 1701) / 2 ^ 142) a e ^ 2 + ∑ i : Place,
        (Streams.lweOf (Streams.pairs 1008) (tester M (fun _ => i) ⊤ G.proof.rel) +
          ∑ u, (mldsa65 real b).euf .closed (forger M (fun _ => i) ⊤ u) + Form.inner (player M (fun _ => i) ⊤))

end Aggregate.Unregistered
