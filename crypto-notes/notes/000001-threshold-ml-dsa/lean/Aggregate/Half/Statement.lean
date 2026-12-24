import Aggregate.Flat3.Statement
import Aggregate.Half.Statement.Rounds
open Aggregate.Flat3 Aggregate.Iop.Fields Fips204

/-!
# The half aggregate at category 3

The verifier holds up to 1,024 keys and reads each signer's pair of polynomials from a table of streams. It gets the set of
signers, their strings `M'` of any form and length, each signer's `w₁`, a digest of the `z` and one proof. Each round of
the proof errs with at most 2^-203, so the error is about 2^-75 at 2^128 classical calls and
2^-1 at 2^192.

An accepted aggregate does not show that signatures exist. It shows triples that a *relaxed* verifier accepts, which
bounds a remainder in place of counting hints. So the bounds rest on relaxed unforgeability of ML-DSA-65 with SHAKE as a
fixed function, an assumption that EUF-CMA does not give. With SHAKE256 as a random oracle it follows for one key from
MLWE, SelfTargetMSIS and two terms on SHAKE128 (`FromLattices`, and `FromLatticesQuantum` with `Runs`). `Joined` carries
that step to the forgers of `Bounds` and `OnDemand`. `QuantumJoined` does so for `Readers`. That step does not cover
keys that also serve a form with SHAKE in its circuit. The bounds by the digest also take ring-LWE of degree 4,096 modulo 2^41 - 1,318,911, with a CBD_8
secret and CBD_128 errors. Their reductions draw all 2^64 streams, except in `OnDemand`. One form of each pays the error
for each honest key, which gives 2^-65 at 2^128 calls for 1,024 keys. The bound `b` limits the loops of honest parties.

The oracle stands for framed SHA-512 and is independent of SHAKE and of the streams. All blocks of one output count as
one call, and the calls of honest provers count among the adversary's. Each forger by extraction decodes one list
(`Decode.decode`, under 2^102 gates), and so does each tester where the error is paid once. The statement is given
in parsed form, its field `small` is not read, and sums over tables are written whole. Two signers with one 64-bit
address are refused, and so is a signer whose stream is short. Valid signatures whose SampleInBall ends within 1,032 bytes
give a proof that is refused with chance 2^-43 at most (`Relaxes`, `Complete` and `OnHash`). Its prover makes 2^30 calls, is shown
to exist and is not tied to the code's.
-/

noncomputable section
namespace Aggregate.Half
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Form Digest.Family
open Aggregate.Flat (Table Addr addr streamed transform bitOf digitsOf keyAt)
open Aggregate.Flat.Ring (source)
open Aggregate.Flat3 (Sys Srt Val Dig Act Calls Reader cv recv need play nine five count nums error quantumError)
open Fips204 (Xof real Bound ml65 pkDecode sampleInBall simpleBitUnpack)
open Aggregate.Reader (Nw cut wordsOf)

/-- The hash of the signatures. ExpandA keeps SHAKE128, and addresses and the list's name keep SHAKE256. `Extracts`, the bounds and `Readers` hold for each
such hash. `Relaxes`, `Accepts`, `Complete` and `OnHash` are stated at SHAKE itself, which is the default. -/
class Shake where
  X : Xof
  expands : X.G = real.G
instance instShake : Shake := ⟨real, rfl⟩

/-! ## The relaxed verifier -/

/-- The challenge of a hash value, if SampleInBall ends within 1,032 bytes, and coefficient `u` of row `k` of an encoded
`w₁`. -/
def challenge [Shake] (ct : Bytes) : Option Fips204.R := Fips204.sampleInBall ml65 Shake.X ⟨1032, 0, 0, 0⟩ ct
@[inherit_doc challenge]
def high (w₁ : Bytes) (k u : ℕ) : ℤ := (simpleBitUnpack ((w₁.drop (128 * k)).take 128) 15).toArray.getD u 0
/-- ExpandA under `X`, run to its end. -/
def expandAt (X : Xof) (rho : Bytes) (k : Fin 6) (m : Fin 5) (i : Fin 256) : ZMod 8380417 :=
  if h : ∃ b, (Fips204.expandA ml65 X b rho).isSome then ((Fips204.expandA ml65 X h.choose rho).get h.choose_spec)[k][m][i] else 0
/-- The key has its length, `z` is short, and `A z - c t₁ 2^13 - 2 γ₂ w₁` has coefficients of size `2 γ₂ + 1` at most, where `c` is the challenge
of `μ` and `w₁` under the hash of `X`. The equation is read under the transform of FIPS 204. -/
def RelaxedAt (X : Xof) (pk M w₁ : Bytes) (z : Fin 5 → Fin 256 → ℤ) : Prop :=
  let key := pkDecode ml65 pk
  let on (f : Fin 256 → ℤ) (u : ℕ) : ℤ := if h : u < 256 then f ⟨u, h⟩ else 0
  pk.length = 1952 ∧ w₁.length = 768 ∧ (∀ m u, |z m u| < 2 ^ 19 - 196) ∧
  ∃ c ∈ Fips204.sampleInBall ml65 X ⟨1032, 0, 0, 0⟩ (X.h (X.h (X.h pk 64 ++ M) 64 ++ w₁) 48),
    ∃ r : Fin 6 → ℕ → ℤ, (∀ k u, |r k u| ≤ 523777) ∧
    ∀ (k : Fin 6) (i : Fin 256), ∑ m : Fin 5, expandAt X key.1 k m i * transform (on (z m)) i -
      transform (on fun u => 2 ^ 13 * key.2[k][u]) i * transform (c.toArray.getD · 0) i =
        transform (fun u => 523776 * high w₁ k u + r k u) i
/-- ML-DSA-65 with hedged signing and the relaxed verifier. The signer answers with a standard signature, and a forgery
is a pair `(w₁, z)`. Honest parties bound their loops by `b`. -/
def relaxedAt (X : Xof) (b : Bound) : Scheme :=
  { mldsa65 X b with
    Sig := Bytes × (Fin 5 → Fin 256 → ℤ)
    sign := fun sk M => Option.map (·, 0) <$> (mldsa65 X b).sign sk M
    verify := fun pk M s => pure (RelaxedAt X pk M s.1 s.2) }
/-- Both at the hash in use. -/
abbrev Relaxed [Shake] := RelaxedAt Shake.X
@[inherit_doc Relaxed]
abbrev relaxed [Shake] := relaxedAt Shake.X
/-- A signature that the standard's verifier accepts within 1,032 bytes of SampleInBall gives a triple that the relaxed verifier accepts, with the `w₁` that
the standard's verifier computes. -/
def Relaxes : Prop := ∀ (b : Bound) pk M sig, b.ball ≤ 1032 → Fips204.verifyInternal ml65 real b pk M sig = some true →
  open Fips204 in let s := sigDecode ml65 sig; let key := pkDecode ml65 pk
  ∃ h ∈ s.2.2, ∃ A ∈ expandA ml65 real b key.1, ∃ c ∈ _root_.Fips204.sampleInBall ml65 real b s.1,
    Relaxed pk M (_root_.Fips204.w1Encode ml65 (Vector.zipWith (Vector.zipWith (_root_.Fips204.useHint ml65)) h ((sub (matrixVectorNTT A ((_root_.Fips204.modq s.2.1).map ntt))
      (scalarVectorNTT (ntt (toRq c)) ((_root_.Fips204.modq (key.2.map (·.map (· * 2 ^ d)))).map ntt))).map intt))) fun m u => s.2.1[m][u]
instance (X : Xof) (b : Bound) : Inhabited (relaxedAt X b).Sig := ⟨(([] : Bytes), 0)⟩

/-! ## Statements -/

/-- A claim with its digest and the encoded `w₁` of each index. -/
structure Shown extends Flat.Shown where
  w₁ : ℕ → Bytes
/-- The vector `z` that digits give. -/
def vector (X : Digits flatRing) (m : Fin 5) (u : Fin 256) : ℤ :=
  ∑ e ∈ range 20, place m e * bitOf X (20 * m + e) u - 524091
namespace Shown
variable [Shake] (x : Shown)
/-- The message representative of index `i`, and the hash value that gives its challenge. -/
def rep (i : ℕ) : Bytes := Shake.X.h (Shake.X.h (x.key i) 64 ++ x.message i) 64
@[inherit_doc rep]
def tilde (i : ℕ) : Bytes := Shake.X.h (x.rep i ++ x.w₁ i) 48
/-- The digits open the digest under the table, and the relaxed verifier accepts each signer's triple. -/
def Holds (T : Table) (d : ℕ → Digits flatRing) : Prop :=
  Digest.Family.Opens flatRing (fun i => T (addr (x.key i))) x.signers x.value d ∧
    ∀ i ∈ x.signers, Relaxed (x.key i) (x.message i) (x.w₁ i) (vector (d i))
/-- The least index with a pair. -/
def first (e : Bytes × Bytes) : ℕ := sInf {i | i ∈ x.signers ∧ (x.key i, x.message i) = e}
/-- The byte of the system. -/
def byte : Cls := Flat3.byte x.toShown + 16
/-- The words that open the transcript: those of the whole form, with each signer's hash value and `w₁` before the digest. -/
def known (id : Val) : List Word :=
  .ofNat _ x.keys.length :: (List.range ((x.keys.length + 63) / 64)).map (fun a =>
    .ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ x.signers then 2 ^ b else 0)) ++ .ofNat _ #x.signers ::
    (List.ofFn (cv id) ++ ((List.range #x.signers).flatMap (fun j => wordsOf (x.rep (x.index j))) ++
      ((List.range #x.signers).flatMap (fun j => wordsOf (x.tilde (x.index j)) ++ wordsOf (x.w₁ (x.index j))) ++ x.ct)))
end Shown

/-! ## The check -/

/-- What the rounds read of the `s` signers. -/
def dataOf [Shake] (y : Flat3.Sys) (T : Table) (s : ℕ) (key tilde w₁ : ℕ → Bytes) (ct : List Word) : Data where
  toDigested := digestOf y T s key 0 ct
  c j u := if j < s then (challenge (tilde j)).elim 0 (·.toArray.getD u 0) else 0
  w₁ j := if j < s then high (w₁ j) else 0
/-- The check on these data, its steps, its grinding values and its trees. -/
def whole (y : Flat3.Sys) (H : Data) : Iop (ℕ → E4) Unit := .after (H.front nine five y) (opening y H.s)
@[inherit_doc whole]
def before (y : Flat3.Sys) : List Step := (dataOf y 0 0 (fun _ => []) (fun _ => []) (fun _ => []) []).steps nine five
@[inherit_doc whole]
def trees (y : Flat3.Sys) (s : ℕ) : Flat3.Plan := plan y s (WordReading.rounds (before y))
/-- The check after the known words: four words of salt, the first root and the rounds. It refuses words left over. -/
def run (y : Flat3.Sys) (H : Data) : Act Unit := do
  let w ← recv 10
  Flat3.play (trees y H.s) (whole y H) (before y ++ openSteps y) (H.grinds nine five ++ openGrinds y) fun _ j => w.getD (4 + j) 0
  fun t => need (t.rest = []) t
section
variable [Shake]
/-- The check once the keys are hashed to `id`. It refuses two signers with one address. -/
def verify (T : Table) (x : Shown) (proof : List Word) (id : Val) : Calls Prop :=
  (systems.lookup x.byte.val).elim (.ret False) fun y =>
  if x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧ x.ct.length = y.digestWords ∧
      ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (challenge (x.tilde i)).isSome then
    (· ≠ none) <$> run y (dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j))
      (fun j => x.w₁ (x.index j)) x.ct) ⟨⟨x.byte, none, 0, x.known id⟩, proof, fun _ _ => none, fun _ => none⟩
  else .ret False

/-! ## The extractor -/

/-- The bytes that the `n` words from place `a` on hold. -/
def bytesAt (m : Words Nw) (a n : ℕ) : Bytes :=
  if h : ∃ b : Bytes, b.length = 8 * n ∧ wordsOf b = (m.1.drop a).take n then h.choose else []
/-- The data of the rounds, read from the words of the keys and the first message. -/
def dataAt (y : Flat3.Sys) (T : Table) (keys m : Words Nw) : Data :=
  let nk := (m.at 0).val
  let s := count m
  let past := 10 + (nk + 63) / 64 + 8 * s
  let index := Nat.nth fun i => i < nk ∧ (m.at (1 + i / 64)).val.testBit (i % 64)
  dataOf y T s (fun j => keyAt keys (index j)) (fun j => bytesAt m (past + 102 * j) 6)
    (fun j => bytesAt m (past + 102 * j + 6) 96) ((m.1.drop (past + 102 * s)).take y.digestWords)
/-- How the game reads a system under the table `T`. -/
def reader (T : Table) (y : Flat3.Sys) : Reader where
  plan m := trees y (count m)
  steps := before y ++ openSteps y
  check l m := if (dataAt y T l m).Ok then whole y (dataAt y T l m) else .done none
  kd m := 2 + ((m.at 0).val + 63) / 64
  near m := near y (count m)
  wit l m _ a := (dataAt y T l m).Witness (slot y a)
@[inherit_doc reader]
def gameAt (T : Table) : Game Srt := Flat3.game (1 / 2 ^ 203) fun b => (systems.lookup b.val).map (reader T)
/-- The code of the table as a level of the list decoder. -/
def level (y : Flat3.Sys) : Lv := Decode.level (group y)
/-- The decoder's counts for the table. -/
def counts : Decode.Counts := [(33249, 56, 3582, 1861888), (132081, 69, 2194, 9113520), (186802, 65, 1465, 12142065)]

/-- The extractor reads the word under the first root from the database, decodes the list of tables near that word, and
gives the digits of each signer's `z` in a witness among them. -/
def extract (log record : Cell Srt → Option Val) (x : Table × Shown) (proof : List Word) : ℕ → Digits flatRing :=
  let m := cut (x.2.known ((log (.keys x.2.words)).getD 0) ++ proof.take 10)
  let rows := ((gameAt x.1).flat record (.first x.2.byte m)).words 1
  (systems.lookup x.2.byte.val).elim 0 fun y =>
  let slots (W : ℕ → Fields.K) := slot y fun c k => W (c * 2 ^ (group y).logMsg + k)
  let W := Decode.decode (y.n + 10) (level y) 102 counts
    (fun W => (dataOf y x.1 #x.2.signers (fun j => x.2.key (x.2.index j)) (fun j => x.2.tilde (x.2.index j))
      (fun j => x.2.w₁ (x.2.index j)) x.2.ct).Witness (slots W))
    fun r c => if c ∈ listed y #x.2.signers then Fields.word ((rows (leaf r)).at (stored c)) else 0
  fun i => digitsOf (Decode.blk (low (slots W (x.2.rank i))))
/-- The check with its relation and its extractor, on one copy of the hash. -/
abbrev core : Outer.Check Srt (Table × Shown) where
  Wit := ℕ → Digits flatRing
  Pf := List Word
  rel x := x.2.Holds x.1
  list x := x.2.words
  name x _ id := .round x.2.byte 0 0 (cut (x.2.known id))
  rest x := verify x.1 x.2
  extract := extract
/-- The check on the hash. A first call names the list by the keys' hashes, and its value keys the call on the keys' words.
Calls on rounds and trees carry a key, which is the hash of the byte and the known words. -/
abbrev compiled := core.named (·.2.hashes) cv
/-- The proof system. -/
def system : ProofSystem (Table × Shown) := compiled.system

/-! ## The two schemes -/

/-- The digest with a string beside it, which an opening repeats at each place. -/
def tagged : DigestScheme Addr :=
  { streamed with
    Value := Value flatRing × Bytes
    Digits := Digits flatRing × Bytes
    Opens := fun T s d X => streamed.Opens T s d.1 (fun α => (X α).1) ∧ ∀ α ∈ s, (X α).2 = d.2
    decode := fun K T s d => (streamed.decode K T s d.1, d.2) }
/-- Its planted table, entry by entry. -/
def planted : Lazy.Pointwise tagged := { Streams.pointwise source Addr with }
variable (b : Bound)
/-- The aggregate, read by its digest. The proof's verifier is given the signers' matrices alone. The string beside the
digest is the `w₁` that the aggregate shows for the pair. -/
def byDigest : Form (relaxed b) tagged where
  Stmt := Table × Shown
  Sub := Shown
  List' := Empty
  Salt := Unit
  proof := system
  hashed _ := False
  admitted T _ x := #x.signers ≤ 1024 ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
    ∀ α ∈ x.places, (source.read (T α)).isSome
  stmt T _ x := (x.cut (Streams.matrices source T), x)
  asserts x := x.pairs
  place _ e := addr e.1
  cover x _ := x.signers.image fun i => addr (x.key i)
  digest x _ e := (x.value, x.w₁ (x.first e))
  unpack _ _ X := (X.2, vector X.1)
/-- The aggregate under any fixed table, read by extraction. In place of a digest stands the extracted pair. -/
def byExtraction (T : Table) : Form (relaxed b) (noDigest (relaxed b).Sig) where
  Stmt := Table × Shown
  Sub := Shown
  List' := Empty
  Salt := Unit
  proof := system
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ x := (T, x)
  asserts x := x.pairs
  place _ _ := ()
  cover _ _ := {()}
  digest x w e := (x.w₁ (x.first e), vector (w (x.first e)))
  unpack _ _ s := s
end

/-! ## The claims -/

/-- The counts serve the decoder at each system, which puts one decoding under 2^102 gates. -/
def Decoded : Prop := ∀ x ∈ systems, Decode.Serves (x.2.n + 10) (level x.2) 102 counts
/-- A control: for each statement that meets the verifier's tests, some values of the hash and some proof make it
accept, and such statements exist. It tests shapes and lengths. -/
def Accepts : Prop := let Fit (x : Shown) := x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
    x.ct.length = (if x.rounded then 1920 else 5248) ∧ ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (challenge (x.tilde i)).isSome
  (∃ x, Fit x) ∧ ∀ T x, Fit x → ∃ R π, Outer.Ends R (system.verify (T, x) π) True
variable [Shake]
/-- **Extraction under each table of matrices,** for classical and for quantum provers. The errors are those of the whole
form. -/
def Extracts : Prop := ∀ T, let S := system.on fun y => Flat.Under T (y.1, y.2.toShown)
  S.Extracts error ∧ ∀ [Fintype S.In] [AddCommGroup S.Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts S compiled.extract (quantumError a e)
/-- **Bounds for classical adversaries.** By the digest they take ring-LWE, relaxed unforgeability and the chance of a wide
trapdoor for each honest key. The error is paid once if the testers extract, and for each honest key if they do not. By
extraction they take relaxed unforgeability alone. -/
def Bounds : Prop := ∀ b, Flat.Classically (byDigest b) (byExtraction b) addr (1 / 2 ^ 276) (Streams.lweOf source) error
/-- **The same bounds by the digest, with streams on demand,** for an adversary that reads `t` of them. Each tester asks
for at most `t + 1024` samples, and each forger makes as many streams, if a submission has at most 1,024 signers. -/
def OnDemand : Prop := ∀ b, Flat.Lazily (byDigest b) addr (1 / 2 ^ 276) planted (·.places) 1024 (Streams.written source) error
section
variable {b : Bound} [Fintype system.In] [AddCommGroup system.Out]
instance : Fintype (byDigest b).proof.In := inferInstanceAs (Fintype system.In)
instance : AddCommGroup (byDigest b).proof.Out := inferInstanceAs (AddCommGroup system.Out)
instance (T) : Fintype (byExtraction b T).proof.In := inferInstanceAs (Fintype system.In)
instance (T) : AddCommGroup (byExtraction b T).proof.Out := inferInstanceAs (AddCommGroup system.Out)
end
/-- **Bounds for quantum adversaries.** `Readers` names the reductions as quantum programs. By the digest the forgers need
no record of the adversary's calls (`Unread`), but must realise a random function, and a pseudorandom one adds a term.
The testers keep a record if the error is paid once. Reads of the streams are not counted, and a tester needs quantum
access to all 2^64 samples. By extraction, each forger simulates the compressed oracle, and that it gains nothing on
SHAKE from its record is a heuristic. -/
def QuantumBounds : Prop := ∀ b [Fintype system.In] [AddCommGroup system.Out] (a e : ℝ), 0 < a → 0 < e →
  Flat.Quantumly (byDigest b) (byExtraction b) addr (1 / 2 ^ 276) (Streams.lweOf source) compiled.extract
    (fun _ => compiled.extract) (quantumError a e)

end Aggregate.Half
