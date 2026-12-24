import Aggregate.Built.Statement.Keys
import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Decoder.Statement.Decode
import Aggregate.Outer.Statement.Compile
import Aggregate.Statement.Lazy
open Aggregate.Iop.Fidelity Aggregate.Iop.Mod.InnerGame Common Compressed

/-!
# The inner proof alone, as a one-proof aggregate

An inner proof shows that up to 4,032 indices of a list of up to 4,096 keys signed, and that the digits of their
signatures open a digest. Used alone it is an aggregate with no inner game. The verifier below registers the list by
calls of the hash, which stands for a verifier that holds the true commitment, and runs the native check on the rows
that the proof opens. That it accepts honest proofs is not proved. The control `Accepts` excludes a check that refuses
all proofs, on a hash whose digests of trees all clash.

The theorems are for an ideal function on cells, independent of SHAKE. A cell is a tree input, or one round's calls with
the chaining value, under a salt that the prover chooses. The same proof framed on SHA-512 would fit this model, and no
specification or code has that form. The built hash does not fit without a heuristic: it is a sponge on the last 12
rounds of the Keccak-f that the relation runs, and it is no random function on cells, since chosen cells clash. Theorem
5.5 of `proofs/aggregate-precomputation.md` treats that sponge on a random permutation, for drawn or hashed salts, so
not for this game.

Registration plays no part in the game: the adversary picks the list. By extraction keys may repeat, so indices do not
count signers. The statement takes one shard and any key for unused indices, where section 3 of specs/aggregate-inner-proof.md fixes one key for them. EUF-CMA
is the game of hedged `Sign_internal` and `Verify_internal` on strings `M'`, and forged strings have up
to 207 bytes. The tests on keys and signatures have no bound on their loops, where the code has one, and testers that
extract must decide them.
-/

noncomputable section
namespace Aggregate.Alone
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Form
open Aggregate.Iop.Fidelity.Shown (System sorts cut kindOf texts foldReader base)
open Aggregate.Iop.Fidelity.Built (cell saltOf)
open Aggregate.Iop.KeyLists (Addr addr)
open Aggregate.Iop.InnerGame (column wordOfCell nums)
open Fips204 (real Bound expandA ml65 pkDecode verifyInternal)
open Aggregate.Iop.Fields (K)

/-! ## Statements -/
/-- The keys with their matrices, the key that fills unused indices, the salt, the set of signers, their messages in the
order of the indices, and the words of the digest. -/
structure Claim where
  (keys : List Bytes) (mats : List Digest.KeyMatrix) (filler : Bytes) (salt : KeyLists.Salt)
  (signers : Finset ℕ) (messages : List Bytes) (words : Digest.Words)
namespace Claim
variable (x : Claim)
/-- The key and the message of index `j`. -/
def pair (j : ℕ) : Bytes × Bytes := (x.keys.getD j x.filler, Entries.gives x.messages x.signers j)
/-- The digits open the digest, and give each signer a signature that the standard's verifier accepts. -/
def Holds (d : ℕ → Digest.Digits) : Prop :=
  Digest.Opens (x.mats.getD · 0) x.signers (Digest.ofWords x.words) d ∧ ∀ j ∈ x.signers, j < x.keys.length ∧
    ∃ b, verifyInternal ml65 real b (x.pair j).1 (x.pair j).2 (signatureOf real (x.pair j).1 (x.pair j).2 (d j)) = some true
/-- The tests on sizes, and that ExpandA ends on each key. -/
def Sized : Prop := x.keys.length ≤ 4096 ∧ (∀ m ∈ x.messages, m.length ≤ 207) ∧
  ∀ pk ∈ x.keys, pk.length = 1952 ∧ ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome
/-- The registered rows, with the class of proof that the size of the list fixes. -/
def tree : Built.Tree :=
  ⟨(classes.find? fun c => c.c.n = (Indices.classOf x.keys.length).ln).getD ⟨Pins.c8, Inner.pins8, Tables.tabs8⟩,
    rowsOf Built.expand ⟨x.keys.length, (x.keys.getD · x.filler), x.filler,
      fun j => entry Mod.pinned (Built.residues (x.mats.getD j 0))⟩, saltOf x.salt⟩
end Claim

/-! ## The verifier -/
/-- A program of calls of the hash. -/
abbrev Calls := _root_.Common.Prog (Cell sorts) fun _ => sorts.Val
/-- One call of the tree hash, which gives seven words. -/
def hash (T : Built.Tree) (rest : List ℕ) (w : List K) : Calls (List K) :=
  (fun v => List.ofFn ((base doms).dig v)) <$> _root_.Common.call (cell T.salt 1 (dom T rest) w)
/-- Registration: the digest at index `i` of the Merkle tree, with the steps `rest` below it. -/
def commit (T : Built.Tree) : List ℕ → ℕ → Calls (List K)
  | [], i => hash T [] (leaf T i)
  | a :: rest, i => do
    hash T (a :: rest) (List.ofFn (← _root_.Common.each (2 ^ a) fun j => commit T rest (2 ^ a * i + j))).flatten
/-- The commitment: the digests at the top of the tree. -/
def cap (T : Built.Tree) : Calls (List K) :=
  (fun ds => (List.ofFn ds).flatten) <$> _root_.Common.each (2 ^ T.x.pins.capLog) fun e => commit T T.steps e
/-- Calls the hash on each input, and keeps the answers. -/
def record : List (Cell sorts) → Calls (DB (Cell sorts) sorts.Val)
  | [] => pure fun _ => none
  | c :: cs => do let v ← _root_.Common.call c; pure ((← record cs).put c v)

/-- A proof: the prover's messages with the chaining values, and the opened rows and nodes at their positions. -/
structure Proof where (chain : Chain sorts) (rows : List (Pos × sorts.Ws))

variable {β : Type} (ys : List (Shown.System β)) (x : Claim) (π : Proof)
/-- The inputs that the check hashes: the rounds, the list of messages, and the opened rows and nodes. -/
def inputs : List (Cell sorts) :=
  let G := game ys doms; let st := π.chain.start
  π.chain.prefixes.map Chain.last ++ .hash st.salt G.msgLab (G.code (texts x.messages)) ::
    π.rows.filterMap fun r => (G.shape st r.1).map fun l => .hash st.salt l.1 r.2
/-- The native check, on the answers `D` and the commitment `com`. The first message has the statement's salt, class,
commitment, signers and digest. The rounds have the calls of the class and are chained, the messages and the opened rows hash to their digests, the
tests of all rounds pass, and the evaluation claims that are left are true. -/
def Passes (com : List K) (D : DB (Cell sorts) sorts.Val) : Prop :=
  let G := game ys doms; let ch := π.chain; let k := kind x.tree.x
  ch.start.salt = x.tree.salt ∧ kindOf ys ch.start = some k ∧
  cut (k.words 0 ch.start.msg) k.cls.before.length k.coms = Fields.word x.keys.length :: com ∧
  (headAt k ch.start).bm = x.signers ∧ (∀ i, (headAt k ch.start).words i.val = x.words i) ∧
  Cut k ch ∧ G.Linked D ch ∧ G.runs ch ∧ G.Named D ch.start [texts x.messages] ∧ Events.Hashed G D ch (π.rows.lookup ·) ∧
  ∃ u, D ch.last = some u ∧ G.accepts ⟨ch, [texts x.messages], default, (π.rows.lookup ·)⟩ (ch.vals D) u
/-- The verifier. -/
def verify : Calls Prop :=
  if x.Sized ∧ (inputs ys x π).length ≤ 2 ^ 20 then do
    let com ← cap x.tree
    pure (Passes ys x π com (← record (inputs ys x π)))
  else pure False
/-- The decoder's counts for the prover's first commitment. -/
def counts : Decode.Counts := [(136113, 14, 57, 1900689), (544452, 14, 57, 7602321), (2228223, 9, 37, 19923039)]
/-- The counts serve the decoder at each class, which puts one decoding under 2^86 gates. -/
def Decoded : Prop := ∀ c ∈ classes, let g := c.pins.g₀
  Decode.Serves (g.kappa + g.logMsg) (Decode.level g) 86 counts
/-- The extractor reads the word under the first commitment of the prover from the database. It decodes the list of
tables near that word, takes the first that meets the circuit, and returns the digits in the slots of the signers. -/
def extract (D : DB (Cell sorts) sorts.Val) : ℕ → Digest.Digits :=
  let st := π.chain.start
  let Z := (headAt (kind x.tree.x) st).on x.messages x.tree.rows
  let word := (reading (innerReader ys doms) (foldReader ys)).rows st ((game ys doms).words D (.first st)) 1
  let gp := Z.pins.g₀
  let W := Decode.decode (gp.kappa + gp.logMsg) (Decode.level gp) 86 counts
    (fun W => Serves Z (Decode.columns gp.logMsg W))
    fun i c => if c ∈ Z.ids₁ then column (wordOfCell (foldReader ys)) Z.ids₁ (word i) c else 0
  fun j => .of fun c g => .of fun u => Decode.digit (Decode.blk (Z.old.slotsOf (Decode.columns gp.logMsg W) (Z.l.slot Mod.pinned j))) (g + 6 * c) u
/-- The inner proof with its relation and its extractor. -/
def compiled : Outer.Compiled (Cell sorts) sorts.Val Claim :=
  ⟨ℕ → Digest.Digits, Proof, Claim.Holds, verify ys, fun _ D x π => extract ys x π D⟩

/-- The list names the three built classes and no other. The check reads nothing else of it. -/
def Reads : Prop := (∀ y ∈ ys, ∃ c ∈ classes, y.kind = kind c) ∧ ∀ c ∈ classes, ∃ y ∈ ys, y.kind = kind c

variable [Fintype (Cell sorts)] [Fintype sorts.Val]
/-- The errors after `n` classical calls, and after `q` calls in superposition in `d` layers beside them. The verifier
makes at most 2^23 calls. -/
def error (n : ℕ) : ℝ := (n + 2 ^ 23) / 2 ^ 218 + 161 * (n + 2 ^ 23) ^ 2 / 2 ^ 449
@[inherit_doc error]
def quantumError (a e : ℝ) (q d n : ℕ) : ℝ := yBound nums q d (n + 2 ^ 23) ((n + 2 ^ 23) / 2 ^ 218) a e ^ 2

/-! ## The two schemes -/
variable (b : Bound)
/-- The pairs that an accepted proof asserts. -/
def Claim.pairs (x : Claim) : List (Bytes × Bytes) := (x.signers.sort (· ≤ ·)).map x.pair
/-- By extraction: the matrices are free, and the digest plays no part. -/
def extracted : Form (mldsa65 real b) (noDigest Bytes) where
  Stmt := Claim
  Sub := Claim
  List' := Empty
  Salt := Unit
  proof := (compiled ys).system
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ x := x
  asserts := Claim.pairs
  place _ _ := ()
  cover _ _ := {()}
  digest x d e := signatureOf real e.1 e.2 (d (sInf {j | j ∈ x.signers ∧ x.pair j = e}))
  unpack _ _ s := s
/-- By the digest: each key has the matrix of its address, and addresses differ. -/
def shown : Form (mldsa65 real b) (moduleDigest Addr) where
  Stmt := Claim
  Sub := Claim
  List' := Empty
  Salt := Unit
  proof := (compiled ys).system
  hashed _ := False
  admitted T _ x := x.keys.length ≤ 4096 ∧ (x.keys.map addr).Nodup ∧ ∀ pk ∈ x.keys, (Digest.matrixOf (T (addr pk))).isSome
  stmt T _ x := { x with mats := x.keys.map fun pk => matrices T (addr pk) }
  asserts := Claim.pairs
  place _ e := addr e.1
  cover x _ := x.signers.image fun j => addr (x.pair j).1
  digest x _ _ := Digest.ofWords x.words
  unpack := signatureOf real

/-! ## The claims -/
/-- **Extraction and soundness** of the inner proof, for classical and for quantum provers. -/
def Extracts : Prop := Reads ys →
  (compiled ys).system.Extracts error ∧ (compiled ys).system.Sound error ∧ ∀ [AddCommGroup sorts.Val] (a e : ℝ),
    0 < a → 0 < e → Quantum.QExtracts (compiled ys).system (compiled ys).extract (quantumError a e)
variable (U : ℕ)
/-- **By extraction.** The ideal function and EUF-CMA of ML-DSA-65, for forgers that run a list decoder. -/
def ByExtraction : Prop := Reads ys → ∀ (A : (extracted ys b).Adversary U) n, Hashes A n →
  advantage A.machine ≤ error n + ∑ u, (mldsa65 real b).euf .closed (forger A.machine (fun _ => ()) (· = u) u)
/-- **By the digest.** Soundness alone, EUF-CMA, and the digest's own Module-LWE problem (rank 16, 2^65 samples). These
reductions draw the whole table of matrices, and `OnDemand` counts reads. -/
def ByDigest : Prop := Reads ys → ∀ (A : (shown ys b).Adversary U) n, Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ U * error n + ∑ u, (mlwe (tester A.machine (aim u) (· = u) ⊤) +
    (mldsa65 real b).euf .closed (forger A.machine (aim u) (· = u) u))
/-- The addresses that a claim names. -/
def Claim.places (x : Claim) : List Addr := (x.filler :: x.keys).map addr
/-- **By the digest, with streams on demand,** for an adversary that reads `t` of them. The error is paid once if the testers
extract. Each tester asks for at most `2 (t + 4097)` samples of that Module-LWE problem, if a claim has at most 4,096 keys. -/
def OnDemand : Prop := Reads ys → ∀ (B : Lazy.Reader (shown ys b) U) n t, Hashes B.whole n →
  let P := Lazy.streams Addr; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let test u good r := Lazy.mix Digest.Family.module r (Lazy.overStreams (Lazy.tester P Claim.places B (aim u) (· = u) good))
  let uf (u : Fin U) := (mldsa65 real b).euf .closed (Lazy.forger P Claim.places B (aim u) (· = u) u)
  (advantage B.whole.machine ≤ error n + ∑ u, (∑ r, Lazy.lwe _ (test u Claim.Holds r) + uf u)) ∧
  (advantage B.whole.machine ≤ U * error n + ∑ u, (∑ r, Lazy.lwe _ (test u ⊤ r) + uf u)) ∧
  (B.Reads Claim.places t 4097 → ∀ u good r, (test u good r).Calls (fun _ => true) (2 * (t + 4097)))
variable [AddCommGroup sorts.Val] (W : Type) [Fintype W] (N : ℕ)
instance : Fintype (extracted ys b).proof.In := ‹Fintype (Cell sorts)›
instance : AddCommGroup (extracted ys b).proof.Out := ‹AddCommGroup sorts.Val›
instance : Fintype (shown ys b).proof.In := ‹Fintype (Cell sorts)›
instance : AddCommGroup (shown ys b).proof.Out := ‹AddCommGroup sorts.Val›
/-- **By extraction, quantum.** The forgers run the adversary against the compressed oracle. That they gain nothing on
SHAKE from its record is a heuristic. -/
def ByExtractionQuantum : Prop := Reads ys → ∀ (A : Quantum.Adversary (extracted ys b) U W N) q d n (a e : ℝ),
  0 < a → 0 < e → A.Meets q d n → let M := A.machine (compiled ys).extract
  advantage A.shadow.machine ≤ quantumError a e q d n + ∑ u, (mldsa65 real b).euf .closed (forger M (fun _ => ()) (· = u) u)
/-- **By the digest, quantum.** `M` is the classical shadow, which reads the hash at all cells and has the adversary's law.
`Readers` names quantum reductions that keep no record, for adversaries that read the table by calls, with Module-LWE
samples in superposition. -/
def ByDigestQuantum : Prop := Reads ys → ∀ (A : Quantum.Adversary (shown ys b) U W N) q d n (a e : ℝ),
  0 < a → 0 < e → A.Meets q d n → let M := A.shadow.machine
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage M ≤ U * quantumError a e q d n + ∑ u, (mlwe (tester M (aim u) (· = u) ⊤) +
    (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u))

end Aggregate.Alone
