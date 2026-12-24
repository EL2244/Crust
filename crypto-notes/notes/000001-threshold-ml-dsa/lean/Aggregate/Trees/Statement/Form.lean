import Aggregate.Built.Statement
import Aggregate.Descent.Statement.Players
import Aggregate.More.Statement.Outer
import Aggregate.Statement.Streams
import Aggregate.Statement.Tail
import Aggregate.Trees.Statement.Node
open Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Digest.Family

/-!
# Tree Moraine: its check, its scheme and its bounds

A list has at most 16,384 keys and a salt that is drawn or hashed from the keys, and all signers sign one message. The
way in which lists get salts is free. At `shown` the reductions draw the whole salt function, so the bounds have content at
`onRequest`, and for calls of the salt hash in superposition through `SaltReaders`. No salting has drawn salts beside such calls. The salt hash is a third random oracle, whose
calls `n` does not count. It reads keys alone, so the adversary names the weights. The verifier holds the identifier of
a registered list, which is the hash of its commitment. The outer hash is a random oracle that stands for framed
SHA-512, and the hash to pairs of polynomials is a uniform table of 2^64 streams. The check leaves out tests of the code
that only refuse more: the form of the commitment and of the message, the length of the aggregate, the caller's policy
and the weight of the signers.

The first bound ends at ring-LWE (degree 4,096, modulus 8380417 * 8257537, a secret from CBD_1, errors from CBD_6, one
sample for each address), at EUF-CMA of hedged `Sign_internal` and `Verify_internal` of ML-DSA-65, and at the inner game.
The classical extraction error alone gives a level of 128 bits. The quantum error is about 2^-13 at 2^64 queries in 2^64
layers and void near 2^70.5 (computed). Each reduction runs the adversary, registration and the list decoder (under 2^95
gates), and here it also holds the table of streams. Matrices, lists and system keys are free in this bound, which also
holds at blank lists, where a witness needs no signature and the inner game carries all. Registration is trusted.

The second bound takes the inner game down to the game at depth 0. It takes the tests on the term lists (`Files.Tested`),
which a program runs and the kernel checks on modules that run/aggregate-kernel-tree.sh generates, and two premises for each level: folds are sound, and an extractor of bounded cost gives a witness
of the middle system. The cost function is free. With a cost that does not count work (a player's chance of winning, for
one) the premises hold at each error and the bound says nothing, so it is no reduction: it unrolls one assumed inequality
for each level, as `Aggregate.Descent` explains. For each cost the premises hold, with no witness, at errors equal to the
value that is bounded. The step down
is no written program, the table is drawn whole, and the growth of cost leaves content at small depths alone. The game
at depth 0 stays an assumption on the fixed inner hash (12 rounds of Keccak-p[1600], a salt of 443 bits).
Roots and keys are free here, and that game has content where the
root comes from the inner hash (`Fixed.hashed`). The game asks that the trapdoor be narrow for all sets of
addresses, and it reads validity by the verifier with no bound, so it is smaller than the game of the note there, and no
challenger is written. It is also wider: an outer node may have three children and name more signers than they hold, and the
listed verifier of a middle proof leaves out the tests that coins and values are not zero. A child that opens two different rows at one place needs no accepting
run to pass. The cost of players is free in this file, and `WholeCosted` fixes it below the top alone. That honest aggregates pass is not proved, and no control
shows an admitted submission that meets
the relation. Parser and statement agree with the code on logged cases. Transcriptions of registration and of the last
test agree on five headers and 33 points. No theorem ties them to the code.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr Salt Vals Dig7 addr wd saltOf bitWords)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)
open Fips204 (real expandA ml65 pkDecode)

/-! ## The outer proof -/

/-- The parts that the theorems on the outer proof leave free: the root that registration computes, the key and the
entries of each middle system, the key and the matrices of each outer system, and the way in which lists get salts. -/
structure Fixed where
  root : List Bytes → List Vals → KeyLists.Salt → Dig7
  middleKey : Size → Dig7
  tables : Size → List (ClaimFold.Entry E4)
  key : Cls → Dig7
  Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4
  salting : Built.Salting

/-- The size class of a list of `n` keys, and the outer circuit of a system byte. -/
def sizeOf (n : ℕ) : Size := if n ≤ 256 then ⟨8, 8⟩ else if n ≤ 1024 then ⟨10, 10⟩ else ⟨14, 10⟩
@[inherit_doc sizeOf] def circuitOf (b : Cls) := outers.find? fun o => o.1 = b.val ∨ o.1 + 2 = b.val
/-- The words of an outer statement. -/
def length (b : Cls) : ℕ := (circuitOf b).elim 0 fun o => o.2.1.bound + 1

/-- A statement: the registered commitment to the key list, the commitment that the check is shown beside the identifier,
the message and the aggregate's bytes. The check reads all counts from the shown commitment. -/
structure Claim where
  com : Words Nw
  shown : Words Nw
  msg : Bytes
  bytes : Bytes

variable (F : Fixed) (J : ℕ)
namespace Claim
variable (x : Claim)
/-- A byte names the system and a byte the depth. A bitmap of the signers follows, and then words. -/
def cls : Cls := x.bytes.getD 0 0
@[inherit_doc cls] def depth : ℕ := (x.bytes.getD 1 0).val
@[inherit_doc cls] def signers : Finset ℕ :=
  {j ∈ range (8 * ((listSize x.shown + 7) / 8)) | (x.bytes.getD (2 + j / 8) 0).val.testBit (j % 8)}
@[inherit_doc cls] def words : List Word := wordsOf (x.bytes.drop (2 + (listSize x.shown + 7) / 8))
/-- The statement of the circuit. The first 184 words are the accumulated claim, and the others are the proof. -/
def statement : List Word := let c := sizeOf (listSize x.shown)
  [1, 65535] ++ List.ofFn (F.key x.cls) ++ (List.range 7).map (fun i => x.shown.at (1 + i)) ++ saltOf x.shown ++
    List.replicate 9 0 ++ x.words.take 184 ++ bitWords x.signers c.words ++ (selWords x.msg).map BitVec.toFin ++
    List.ofFn (F.middleKey c) ++ [KeyLists.wd (64 + 2 * x.depth)]
/-- The tests that call no hash: the system serves the list, there are signers, all in the list, the message is short, the
depth is at most `J`, and the middle system's tables take the accumulated value at the accumulated point. -/
def Fits : Prop := let n := listSize x.shown
  1 ≤ n ∧ n ≤ 16384 ∧ (∃ o ∈ circuitOf x.cls, o.2.1 = sizeOf n) ∧ x.signers.Nonempty ∧ x.signers ⊆ range n ∧
    x.msg.length ≤ 207 ∧ x.depth ≤ J ∧ 184 ≤ x.words.length ∧
    (parts F.tables).holds (sizeOf n, accOf fun i => ((x.statement F).getD i 0).val)
/-- The input of the verifier of the outer proof under the identifier `id`. -/
def core (id : Val) : More.Claim := ⟨cv id, x.cls, x.statement F⟩
end Claim

/-- The shown commitment is the registered one, the tests pass, and the words meet the circuit's constraints. -/
def Relation (x : Claim) (w : ℕ → K) : Prop := x.shown = x.com ∧ x.Fits F J ∧ (More.keyed F.Ms length).rel (x.core F 0) w
/-- The check with its relation and its extractor, on one copy of the hash. The shown commitment must hash to the
identifier. The extractor is the list decoder of `More.extract`. -/
abbrev check : Outer.Check Srt Claim where
  Wit := ℕ → K
  Pf := Unit
  rel := Relation F J
  list x := x.com
  name x _ id := (x.core F id).name.2
  rest x _ id := .ask (.keys x.shown) fun u => if cv u = cv id ∧ x.Fits F J then
    (· ≠ none) <$> Outer.prog (More.check F.Ms length (x.core F id) (x.words.drop 184)) else .ret False
  extract log record x _ := More.extract F.Ms length log record (x.core F ((log (.keys x.com)).getD 0)) (x.words.drop 184)
/-- The outer proof system. Calls on rounds and trees carry a key of eight words. -/
def system : ProofSystem Claim := ((check F J).keyed cv).system
/-- The errors after `n` classical calls, and after `q` calls in superposition in `d` layers beside them. The check makes
at most 1,703 calls. -/
def error (n : ℕ) : ℝ := (n + 1703) / 2 ^ 142 + (n + 1703) ^ 2 / 2 ^ 257
@[inherit_doc error] def quantumError (a e : ℝ) (q d n : ℕ) : ℝ :=
  Chains.yFR { CompileOuter.nums 241 with nb := 201326590 } q d (n + 1703) ((n + 1703) / 2 ^ 142) a e ^ 2

/-! ## The scheme -/

/-- The streams that give pairs of polynomials, and a table of streams by address. -/
def source : Streams.Source (KeyMatrix treeRing) := Streams.pairs 6048
@[inherit_doc source] abbrev Table : Type := Addr → source.X
/-- The digest. A value names the addresses that it sums, since the aggregate does not show them. -/
abbrev digest : DigestScheme Addr :=
  let D := Streams.digest source Addr
  { D with Value := Finset Addr × D.Value, Opens T _ d := D.Opens T d.1 d.2, decode K T _ d := D.decode K T d.1 d.2 }
/-- The pair of ring elements that a digest sum stands for. Coefficient `16 x + p` is coefficient `x` of part `p`. -/
def valueOf (d : DigestSum) : Value treeRing := .of fun t _ => .of fun u =>
  let y (a : ℕ) : ZMod Digest.P := d (.ofNat _ (a + 4 * (u.val % 16) + u.val / 1024))
    (.ofNat _ (4 * (u.val / 16 % 16) + u.val / 256 % 4))
  t.elim (fun _ => 2 ^ 14 * y 0 + Digest.Ω * y 64) fun _ => if u.val % 16 < 11 then Digest.Ω * y 128 else 0
/-- The keys of a list of keys with weights, key `j`, its pair, and the values of the pairs as registration reads them. -/
def keys (l : Lst) : List Bytes := l.map Prod.fst
@[inherit_doc keys] def key (l : Lst) (j : ℕ) : Bytes := (keys l).getD j []
@[inherit_doc keys] def pairOf (T : Table) (l : Lst) (j : ℕ) : KeyMatrix treeRing := Streams.matrices source T (addr (key l j))
@[inherit_doc keys] def pairs (T : Table) (l : Lst) : List Vals := (List.range l.length).map fun j r =>
  .ofNat _ (Streams.values (limit := 6048) (pairOf T l j) r).val
/-- The commitment: a word with the version, the count of keys and a flag for unit weights, the root, the salt and the
weights. -/
def build (T : Table) (l : Lst) (σ : KeyLists.Salt) : Words Nw :=
  let u := if ∀ x ∈ l, x.2 = 1 then 1 else 0
  cut (KeyLists.wd (0x6f + 2 ^ 8 * u + 2 ^ 32 * l.length) :: List.ofFn (F.root (keys l) (pairs T l) σ) ++
    wordsOf (List.ofFn σ) ++ if u = 1 then [] else l.map fun x => KeyLists.wd x.2)
/-- Registration takes the list: it has at most 16,384 keys of the right length at distinct addresses, each address has a
pair, and ExpandA ends on each key. -/
def Taken (T : Table) (l : Lst) : Prop := l.length ≤ 16384 ∧ ((keys l).map addr).Nodup ∧ ∀ pk ∈ keys l, pk.length = 1952 ∧
  (source.read (T (addr pk))).isSome ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome

/-- The input of the salt hash: the hashes of the keys, in the order of the list. -/
def Name : Type := {s : Bytes // s.length ≤ 64 * 16384}
instance : Fintype Name := (List.finite_length_le (Fin 256) (64 * 16384)).fintype
@[inherit_doc Name] def nameOf (l : List Bytes) : Name := ⟨(l.flatMap tr).take (64 * 16384), List.length_take_le _ _⟩
/-- Registration draws the salt for a list, or a random oracle gives it on the name of the keys. The adversary chooses at
each call. -/
def onRequest : Built.Salting :=
  { List' := Lst ⊕ Name, Value := KeyLists.Salt, hashed l := l.isRight, fits _ _ _ := True
    registered lists l σ := (.inl l, σ) ∈ lists ∨ (.inr (nameOf (keys l)), σ) ∈ lists }
/-- The whole salt function is drawn after the table and shown to all, and reductions draw it whole too. -/
def shown : Built.Salting :=
  { List' := Empty, Value := Name → KeyLists.Salt, hashed _ := False, registered _ _ _ := True, fits salts l σ := σ = salts (nameOf l) }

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

/-- The scheme, for checks up to depth `J`. `covering` reads, from the circuit's words, the tuple that holds an index. A salt
that does not fit leaves a statement with no bytes, which the check refuses. -/
def form (covering : Sub → (ℕ → K) → ℕ → Written ℕ DigestSum) (b : Fips204.Bound) : Form (mldsa65 real b) digest where
  Stmt := Claim
  Sub := Sub
  List' := F.salting.List'
  Salt := F.salting.Value
  finite := F.salting.finite
  inhabited := F.salting.inhabited
  proof := system F J
  hashed := F.salting.hashed
  admitted T lists o := F.salting.registered lists o.list o.salt ∧ Taken T o.list
  stmt T s₀ o := if F.salting.fits s₀ (keys o.list) o.salt then o.claim F T else { o.claim F T with bytes := [] }
  asserts o := (o.seen.signers.sort (· ≤ ·)).map fun j => (key o.list j, o.msg)
  place _ e := addr e.1
  cover _ _ := ∅
  digest o w e := let t := covering o w ((keys o.list).idxOf e.1)
    (t.set.image fun j => addr (key o.list j), valueOf t.digest)
  unpack pk M Y := signatureOf real pk M (spread (limit := 6048) Y)

/-! ## The instance on the term lists, and the tree game -/

variable (f : Files)
/-- The tables and matrices come from the lists. -/
def fixed : Fixed :=
  { F with tables := f.entries, Ms b := (circuitOf b).elim 0 fun o => (Tie.read (f.outer o.1)).elim 0 Tie.mats }
/-- The places of digits in a ring element, and the tree with its tests. -/
abbrev Spot : Type := {u : Fin 4096 // u.val % 16 < 11}
@[inherit_doc Spot] abbrev shape : Shape := (parts f.entries).shape Spot Digest.P (tests f.entries)
/-- The outer node that the circuit's words give, and its first child whose tuple holds the index `j`. -/
def outerOf (o : Sub) (w : ℕ → K) : Option (parts f.entries).Node := (circuitOf o.seen.cls).map fun c =>
  outerNode f.entries c.2.1 (fun v => w ((Mod.Compiled.pinOf More.pinned o.seen.cls).ly.phys
    (Tie.addrOf c.2.2.2 (f.outerPlace c.1) v))) c.2.2.1
@[inherit_doc outerOf] def child (o : Sub) (w : ℕ → K) (j : ℕ) : Option (parts f.entries).Obj := (outerOf f o w).bind fun n =>
  ((shape f).kids n).find? fun | .middle x _ r => j ∈ (x.tuple r).set | .inner .. => false
/-- The built scheme. -/
abbrev scheme (b : Fips204.Bound) := form (fixed F f) J
  (fun o w j => match child f o w j with | some (.middle x _ r) => x.tuple r | _ => ⟨∅, 0, 0, 0⟩) b

section
variable (K : Digest.Family.Trapdoor treeRing) (M : ℕ → KeyMatrix treeRing) (star : Option ℕ)
/-- The lower element of a digest, less the secret times the upper one. -/
def phase : DigestSum →+ Spot → ZMod Digest.P where
  toFun d u := (valueOf d (.inr 0) 0 - red _ K 0 0 * valueOf d (.inl 0) 0) u.1
  map_zero' := by
    have : valueOf 0 = 0 := by ext t g u; rcases t with t | t <;> simp [valueOf]
    funext u
    simp only [this, Matrix.zero_apply, mul_zero, sub_zero, Pi.zero_apply]
    exact Digest.Poly.zero_apply _
  map_add' d e := by
    have : valueOf (d + e) = valueOf d + valueOf e := by
      ext t g u; rcases t with t | t <;> simp [valueOf] <;> [ring; (split_ifs <;> ring)]
    funext u
    simp only [this, Matrix.add_apply, mul_add, add_sub_add_comm, Pi.add_apply]
    exact Digest.Poly.add_apply _ _ _
/-- The error in the pair of index `i`, as the least integers in their classes. -/
def noise (i : ℕ) : RZ treeRing := .of fun u =>
  ((M i (.inr 0) 0 - red _ K 0 0 * M i (.inl 0) 0 - if star = some i then Digest.Λ • 1 else 0 : RP treeRing) u).valMinAbs
/-- The digits with the values `X`. -/
def digitsOf (X : Spot → ℤ) : Digits treeRing := .of fun _ _ => .of fun u => if h : u.val % 16 < 11 then X ⟨u, h⟩ else 0
/-- The trapdoor of the tree game. Each range has its middle at the middle digits, or at the middle remainders of one
inner proof, which are 12,795 and 33,542,335. -/
def trapdoor (valid : Digits treeRing → Prop) : Descent.Trapdoor ℕ Spot :=
  let mid : RZ treeRing := .of fun v => (Digest.Family.half (treeRing.bound 0 0 v) : ℕ)
  let radius (i : ℕ) (u : Spot) : ℤ := ∑ v, |noise K M star i (u.1 - v)| * mid v
  let centre (u : Spot) : ℤ := (K 0 0 * .of fun _ => 12795 : RZ treeRing) u.1 - 33542335
  let rest : ℤ := (∑ v, |K 0 0 v|) * 12795 + 33542335
  { lo i u := (noise K M star i * mid) u.1 - radius i u, hi i u := (noise K M star i * mid) u.1 + radius i u
    loF u := centre u - rest, hiF u := centre u + rest, star := star
    good X := InRange _ (digitsOf X) ∧ valid (digitsOf X), Λ := Digest.Λ, capS := 6048, capI := 64 }
end

variable (b : Fips204.Bound)
/-- What the game fixes, from the challenger's view and the list, salt and message that the player names: the public
values of that registration, and the trapdoor at the key whose address the player named, which must be narrow. -/
def run (h : (scheme F J f b).Held) (o : Sub) : (shape f).Run :=
  let c := sizeOf o.list.length
  let star := ((keys o.list).map addr).idxOf? h.place
  { pub := (c, (List.ofFn (F.middleKey c) ++ (List.ofFn (F.root (keys o.list) (pairs h.table o.list) o.salt) ++
      saltOf (build F h.table o.list o.salt)) ++ (selWords o.msg).map BitVec.toFin).map (·.val))
    trapdoor := trapdoor h.trapdoor (pairOf h.table o.list) star fun Y => ∀ j ∈ star,
      Valid (mldsa65 real b) (key o.list j) o.msg ((scheme F J f b).unpack (key o.list j) o.msg Y)
    phase := phase h.trapdoor, covered := Set.Iio o.list.length
    valid := (F.salting.registered h.lists o.list o.salt ∧ F.salting.fits h.salt (keys o.list) o.salt) ∧ Taken h.table o.list ∧ o.msg.length ≤ 207 ∧
      Streams.narrow source h.trapdoor ((digest.shift h.place).symm h.table) }
/-- A move of the tree game, and the move that a candidate of the inner game gives. -/
abbrev Play := Move (shape f) Sub
@[inherit_doc Play] def moveOf (lose : Play f) (y : (scheme F J f b).Candidate) : Play f :=
  ((outerOf f y.sub y.wit).bind fun n => (child f y.sub y.wit ((keys y.sub.list).idxOf y.pair.1)).map fun k =>
    (y.sub, n, k)).getD lose
/-- The words `W` meet the middle system's constraints on the statement of a middle proof, at the table that its run names. -/
def Satisfies : (parts f.entries).Obj → (ℕ → K) → Prop
  | .middle x π _, W => ((Core.pinned x.pub.1).system π.1.run.code (f.matrices x.pub.1) π.1.words).sys.Witness W
  | .inner .., _ => False
/-- An extractor returns a move and words. Read as a node, the words serve the descent. -/
def asNode (E : (scheme F J f b).Player (Play f × (ℕ → K))) : (scheme F J f b).Player (Play f × (shape f).Node) :=
  thenApply E fun _ m => (m.1, match m.1.2.2 with
    | .middle x π _ => f.node x.pub.1 π.1.run.code m.2
    | .inner .. => m.1.2.1)
/-- **The premise on recursion** at level `j + 1`: as `Descent.Knowledge`, where the extractor must give a witness of the
middle system. -/
def Witnessed {Cost : Type} [Preorder Cost] (cost : (scheme F J f b).Player (Play f) → Cost)
    (ext : (scheme F J f b).Player (Play f) → (scheme F J f b).Player (Play f × (ℕ → K))) (εK a : Cost → ℝ) (j : ℕ) : Prop :=
  ∀ g Z, cost Z ≤ g → √(pr (law (run F J f b) Z) (Accepted _ j)) ≤ √(εK g + pr (Common.Env.closed.law (challenge (ext Z)))
    fun r => Accepted _ j (out (run F J f b) r.1 r.2.1) ∧
      ((shape f).level r.2.1.2.2 = j + 1 → Satisfies f r.2.1.2.2 r.2.2)) + a g

/-! ## The claims -/

/-- **Extraction,** for classical and for quantum provers, whatever the roots, keys and matrices are. -/
def Extracts : Prop := ∀ F J, (system F J).Extracts error ∧ ∀ [Fintype (system F J).In] [AddCommGroup (system F J).Out]
  (a e : ℝ), 0 < a → 0 < e → Quantum.QExtracts (system F J) ((check F J).keyed cv).extract (quantumError a e)
/-- A control: the check accepts some statement on some values of the hash. -/
def Accepts : Prop := ∃ F J x R, Outer.Ends R ((system F J).verify x ()) True

/-- **The bound for classical adversaries** against `U` honest keys, with `n` calls of the outer hash. -/
def Headline : Prop := ∀ F J f b U n (A : (scheme F J f b).Adversary U), Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ error n + ∑ u, (Streams.lweOf source (tester A.machine (aim u) (· = u) (Relation (fixed F f) J)) +
    (mldsa65 real b).euf .closed (forger A.machine (aim u) (· = u) u) + Form.inner (player A.machine (aim u) (· = u)))
/-- **The bound for quantum adversaries.** Testers, forgers and players are classical runs of the adversary beside a
compressed oracle, which draw all 2^64 streams. `Readers` is another bound, with named quantum programs and ring-LWE on
samples in superposition. That the record does not help against SHAKE or the inner hash is a heuristic. -/
def HeadlineQuantum : Prop := ∀ F J f b U W [Fintype W] N [Fintype (scheme F J f b).proof.In]
    [AddCommGroup (scheme F J f b).proof.Out] (A : Quantum.Adversary (scheme F J f b) U W N) q d n (a e : ℝ),
  0 < a → 0 < e → A.Meets q d n →
  let M := A.machine ((check (fixed F f) J).keyed cv).extract
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.shadow.machine ≤ quantumError a e q d n + ∑ u,
    (Streams.lweOf source (tester M (aim u) (· = u) (Relation (fixed F f) J)) +
      (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) + Form.inner (player M (aim u) (· = u)))

/-- **A win of the inner game is a win of the tree game** at depth `J`, but for 2^-276 over the trapdoor, if the lists pass
their tests. -/
def Enters : Prop := ∀ F J f b, f.Tested → ∀ lose Z, Form.inner Z ≤ 1 / 2 ^ 276 +
  Z.wins fun h y => Win (shape f) J (out (run F J f b) h (moveOf F J f b lose y))
/-- **The descent.** If the lists pass their tests, sound folds and one extractor of witnesses for each level bound the inner
game of a classical player by the game at depth 0, at the grown cost. It has content only for a cost that counts work. -/
def Descends : Prop := ∀ F J f b, f.Tested → ∀ (Cost : Type) [Preorder Cost] cost h lose
    (Z : (scheme F J f b).Player (Option (scheme F J f b).Candidate)) (ext : ℕ → _ → _) (grow : Cost → Cost) (εF εK a : Cost → ℝ) (g : Cost),
  let C := players (run F J f b) cost h
  let Z' := thenApply Z fun _ y => y.elim lose (moveOf F J f b lose)
  let ext' j Z := asNode F J f b (ext j Z)
  ¬ (shape f).rel lose.2.1 → (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) →
  (∀ j < J, FoldSound C εF j ∧ Grows C (extract C ext' j) grow ∧ Witnessed F J f b cost (ext j) εK a j) → cost Z' ≤ g →
  cost (descend C (extract C ext') J Z') ≤ grow^[J] g ∧ Form.inner Z ≤ 1 / 2 ^ 276 + (√(∑ k ∈ range J, (εF (grow^[k] g) + εK (grow^[k] g)) +
    pr (law (run F J f b) (descend C (extract C ext') J Z')) (Win _ 0)) + ∑ k ∈ range J, a (grow^[k] g)) ^ 2

/-- **The joined bound,** from a classical forger down to depth 0, under the tests on the lists and the two premises for each
level. All terms but the extraction error are paid for each honest key. -/
def Whole : Prop := ∀ F J f b U n (A : (scheme F J f b).Adversary U), f.Tested → Hashes A n →
  ∀ (Cost : Type) [Preorder Cost] cost h lose (ext : ℕ → _ → _) (grow : Cost → Cost) (εF εK a : Cost → ℝ) (g : Cost),
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let C := players (run F J f b) cost h
  let Z (u : Fin U) := thenApply (player A.machine (aim u) (· = u)) fun _ y => y.elim lose (moveOf F J f b lose)
  let ext' j Z := asNode F J f b (ext j Z)
  ¬ (shape f).rel lose.2.1 → (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) →
  (∀ j < J, FoldSound C εF j ∧ Grows C (extract C ext' j) grow ∧ Witnessed F J f b cost (ext j) εK a j) →
  (∀ u, cost (Z u) ≤ g) → (∀ u, cost (descend C (extract C ext') J (Z u)) ≤ grow^[J] g) ∧ advantage A.machine ≤ error n + ∑ u,
    (Streams.lweOf source (tester A.machine (aim u) (· = u) (Relation (fixed F f) J)) +
      (mldsa65 real b).euf .closed (forger A.machine (aim u) (· = u) u) + (1 / 2 ^ 276 +
      (√(∑ k ∈ range J, (εF (grow^[k] g) + εK (grow^[k] g)) +
        pr (law (run F J f b) (descend C (extract C ext') J (Z u))) (Win _ 0)) + ∑ k ∈ range J, a (grow^[k] g)) ^ 2))

/-- The same shape for quantum forgers, where the players hold the compressed oracle. The cost is free here too, so this is
no reduction, and no form at a fixed cost is stated for quantum players. -/
def WholeQuantum : Prop := ∀ F J f b U W [Fintype W] N [Fintype (scheme F J f b).proof.In]
    [AddCommGroup (scheme F J f b).proof.Out] (A : Quantum.Adversary (scheme F J f b) U W N) q d n (a' e : ℝ),
  0 < a' → 0 < e → A.Meets q d n → f.Tested →
  let M := A.machine ((check (fixed F f) J).keyed cv).extract
  ∀ (Cost : Type) [Preorder Cost] cost h lose (ext : ℕ → _ → _) (grow : Cost → Cost) (εF εK a : Cost → ℝ) (g : Cost),
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let C := players (run F J f b) cost h
  let Z (u : Fin U) := thenApply (player M (aim u) (· = u)) fun _ y => y.elim lose (moveOf F J f b lose)
  let ext' j Z := asNode F J f b (ext j Z)
  ¬ (shape f).rel lose.2.1 → (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) →
  (∀ j < J, FoldSound C εF j ∧ Grows C (extract C ext' j) grow ∧ Witnessed F J f b cost (ext j) εK a j) →
  (∀ u, cost (Z u) ≤ g) → (∀ u, cost (descend C (extract C ext') J (Z u)) ≤ grow^[J] g) ∧
   advantage A.shadow.machine ≤ quantumError a' e q d n + ∑ u,
    (Streams.lweOf source (tester M (aim u) (· = u) (Relation (fixed F f) J)) +
      (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) + (1 / 2 ^ 276 +
      (√(∑ k ∈ range J, (εF (grow^[k] g) + εK (grow^[k] g)) +
        pr (law (run F J f b) (descend C (extract C ext') J (Z u))) (Win _ 0)) + ∑ k ∈ range J, a (grow^[k] g)) ^ 2))

/-- **What depth 0 asks.** A digest sum that digits open with the remainders of one inner proof, where the digits at the
planted index are valid, is decodable under each trapdoor. So a winner at depth 0 wraps an inner proof whose count is
false, or whose digest has no such opening. -/
def Opened : Prop := ∀ K M star valid (s : Finset ℕ) d X, #s ≤ 6048 → Digest.Family.Opens (ring 6048) M s (valueOf d) X →
  (∀ j ∈ star, j ∈ s → valid (X j)) → Decodable (trapdoor K M star valid) ⟨s, #s, 1, phase K d⟩

end Aggregate.Tree
