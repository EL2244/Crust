-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Statement.Suite
import Refine.Flat.Statement.Tables
import Refine.Flat.Statement.Game
import Rust.FlatVerifyRegistered.Funs

/-! # The calls and the game of the registered form

The claims bind the calls derive, derive_bytes and verify, and the header and identifier of a table. The kinds of refusals
and their order are those of the specification, and the name of the failed test in a refused proof is not bound. The
message is a string M' of 207 bytes at most, whose form verify does not test.

The claims read the default build, which has neither of the features threads and vector. There the macro spread is a loop,
the macro both is two checks that each run to their end, and Runner has no method. The constant PROVED_BUILD tells whether these
features are off, and a program that links the prover gets both. The crates mldsa and ct below are read under the translator's
flag cfg(lean), which leaves out wiping and barriers. The claims take that the crate's two files are the tables of Refine.Flat.Tables
and that its test of these files passes, so the refusal on changed files is not bound. verify does not run that test. A holder of an
identifier relies on the compiler, which tests the same digests by a second SHA-512 that no claim reads. The claims take too that a
caller's views of keys return with one answer each, and that memory does not run out. Flat/Statement/Game gives the limits that
all games share, Suite the sizes of the classical error, and RegisteredQuantum the quantum bounds. -/

noncomputable section
namespace Refine.FlatRegistered.Listed
open Aeneas Aeneas.Std Result Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Aggregate (Sha Block bytes slice bytesOf)
open Aggregate.Iop (Word)
open Aggregate.Registered (In byDigest byExtraction system error entries)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Reader (wordsOf)
open Fips204 (real)
open registered.derive (KeyTable)

/-- The frames of this build. -/
abbrev frames := (cells suite tag).withStreams
/-- The crate holds the two tables, and its SHA-512 frames the hash G and the streams T. -/
def Under (X : Ext) (G : In suite → Val) (T : Addr → Stream) : Prop :=
  bytes X.terms.val = Tables.terms ∧ bytes X.constants.val = Tables.constants ∧ frames.Frames X.sha512 (both G T)

/-! ## Registration -/

/-- The table holds the header and the identifier of the model's registration, the hash of each key with the mark of
an absent one, and the registered columns. -/
def IsTable [Ext] (G : In suite → Val) (T : Addr → Stream) (pks : List Bytes) (t : KeyTable) : Prop :=
  Listable pks ∧
  (∃ cb, Registers suite G T pks cb ∧ t.header.bytes ⦃ b => bytes b.val = bytesOf cb ⦄ ∧
    t.header.id ⦃ i => bytes i.val = idOf suite G cb ⦄ ∧ bytes t.id.val = idOf suite G cb ∧
    t.header.keys.val = pks.length ∧ t.header.n.val = (listOf pks).n ∧ ∀ i : Usize, i.val < pks.length →
      t.header.label i ⦃ l => l.val = Aggregate.Registered.labelOf cb (8 + suite.hw) (listOf pks).n i ⦄) ∧
  KeyTable.impl.header t = ok t.header ∧ KeyTable.impl.id t = ok t.id ∧ KeyTable.impl.indices t = ok t.indices.deref ∧
  KeyTable.impl.columns t = ok t.columns ∧
  List.Forall₂ (fun pk (x : registered.derive.Listed) => bytes x.tr.val = real.h pk 64 ∧ x.absent = (pairsOf T (addr pk)).isNone)
    pks t.indices.val ∧
  t.columns.values.val.map (·.val.map (·.val)) =
    (List.range 276).map fun a => (List.range (2 ^ ((listOf pks).n + 6))).map (columnOf T pks a)
/-- derive refuses the lists that cannot be registered, and registers all others. -/
def Derives : Prop := ∀ [X : Ext] G T, Under X G T → ∀ (R : Type) (runner : run.Runner R) r (list : Slice (Array U8 1952#usize)),
  KeyTable.derive runner list r ⦃ out => match out with
    | .Ok t => IsTable G T (list.val.map fun k => bytes k.val) t
    | .Err e => e = .Unsupported ∧ ¬ Listable (list.val.map fun k => bytes k.val) ⦄
/-- derive_bytes first names the least index with another length. -/
def DerivesBytes : Prop := ∀ [X : Ext] G T, Under X G T → ∀ (R K : Type) (runner : run.Runner R) r
  (view : core.convert.AsRef K (Slice U8)) (f : K → Slice U8), (∀ k, view.as_ref k = ok (f k)) → ∀ list : Slice K,
  let pks := list.val.map fun k => bytes (f k).val
  KeyTable.derive_bytes view runner list r ⦃ out => match out with
    | .Ok t => IsTable G T pks t
    | .Err e => ¬ Listable pks ∧ match pks.findIdx? (·.length ≠ 1952) with
      | some i => ∃ j : Usize, j.val = i ∧ e = .KeyLength j
      | none => e = .Unsupported ⦄

/-! ## The check -/

/-- The result is of the kind v, and an acceptance returns the set indices, rising. -/
def Says (v : Outcome) (s : Finset ℕ) : core.result.Result (alloc.vec.Vec Usize) Refused → Prop
  | .Ok indices => v = .accepted ∧ indices.val.map (·.val) = s.sort (· ≤ ·)
  | .Err .Header => v = .header
  | .Err .Unsupported => v = .unsupported
  | .Err .Length => v = .length
  | .Err .Address => v = .address
  | .Err (.Proof _) => v = .proof
  | .Err (.KeyLength _) => False
/-- On all bytes, verify returns the outcome of the model. -/
def Verifies : Prop := ∀ [X : Ext] G T, Under X G T → ∀ (R : Type) (runner : run.Runner R) r (id header message object : Slice U8),
  registered.api.verify runner id header message object r ⦃ out =>
    Says (outcome suite (bytes message.val) (bytes object.val) G (bytes id.val) (bytes header.val))
      (signersOf (keysIn (wordsOf (bytes header.val))) (bytes object.val)) out ⦄

/-- **Refinement of the registered form.** These calls return on all bytes and give what the model gives. -/
def Claim : Prop := Derives ∧ DerivesBytes ∧ Verifies ∧ frames.Apart

/-! ## The game -/

/-- The inputs of a registration and of a check. The adversary chooses the header too. -/
structure Play where
  list : Slice (Array U8 1952#usize)
  (header message object : Slice U8)
/-- The keys as bytes. A list that is too long to register counts as empty. -/
def Play.keys (y : Play) : List Bytes := if y.list.length ≤ 2 ^ 14 then y.list.val.map fun k => bytes k.val else []
/-- The code registers the keys and checks the object under the identifier that it derived. It gives the pairs at the
returned indices. -/
def code (h : Sha) (y : Play) : Result (Option (List (Bytes × Bytes))) :=
  letI : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  let serial : run.Runner Unit := ⟨⟩
  Std.bind (KeyTable.derive serial y.list ()) fun
    | .Err _ => ok none
    | .Ok t => Std.bind (registered.api.verify serial t.id.to_slice y.header y.message y.object ()) fun
      | .Err _ => ok none
      | .Ok indices => ok (some (indices.val.map fun i => (y.keys.getD i.val [], bytes y.message.val)))
/-- The inputs as a statement and a proof of the model. -/
def Play.read (y : Play) : Aggregate.Registered.Claim × List Word × List Word :=
  let cb := wordsOf (bytes y.header.val)
  let x := claimOf y.keys cb (bytes y.message.val) (bytes y.object.val)
  (x.1, cb, x.2)
/-- **The whole run.** The code accepts exactly where the model's registration and check accept, on a list that can be
registered, a header of whole words and an object that is laid out. -/
def Refined : Prop := ∀ h G T, frames.Frames h (both G T) → ∀ y : Play,
  code h y = ok (if Listable y.keys ∧ 8 ∣ y.header.length ∧
      Laid (Aggregate.Registered.countOf y.read.2.1) (bytes y.object.val) ∧
      Accepts G (Aggregate.Registered.verify suite (pairsOf T, y.read.1) y.read.2) then some y.read.1.pairs else none)
/-- The two forms of the model: read by the digest, or by extraction under the pairs of T. -/
abbrev digested (b : Fips204.Bound) := byDigest suite b
@[inherit_doc digested]
abbrev extracted (b : Fips204.Bound) (T : Addr → Stream) := byExtraction suite b (pairsOf T)

/-- **The game carries, for adversaries that call the model's hash.** The code runs on the function that G, the streams
and any r give. Nothing is claimed for calls of SHA-512 on bytes in superposition. -/
def Carried : Prop := ∀ b U (r : Sha),
  let sha (G : In suite → Val) (T : Addr → Stream) := frames.patch (both G T) r
  (∀ [Fintype (digested b).proof.In] (A : OnCells (digested b) U Play),
    onCells (F := digested b) code sha A ≤ advantage (A.model Play.read).machine) ∧
  ∀ T [Fintype (extracted b T).proof.In] (A : OnCells (extracted b T) U Play),
    onCells (F := extracted b T) code (fun G _ => sha G T) A ≤ advantage (A.model Play.read).machine

section
variable [Fintype (Slice U8)] [Fintype Block] {b : Fips204.Bound} {U : ℕ}
/-- The model's adversaries for one that calls SHA-512. By the digest it reads the streams on demand, and by extraction
the streams are fixed. -/
def reading (A : OnBytes (digested b) U Play) : Lazy.Reader (digested b) U := fun pk _ =>
  relayed Play.read frames (fun c => call (Sum.inl (Sum.inl c)))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => padded <$> call (Sum.inl (Sum.inr α))) A pk
@[inherit_doc reading]
def fixed (T : Addr → Stream) (A : OnBytes (extracted b T) U Play) : (extracted b T).Adversary U := fun pk _ _ =>
  relayed Play.read frames (fun c => call (Sum.inl c))
    (Sum.rec (fun c => padded <$> call (Sum.inr c)) fun α => pure (padded (T α))) A pk
end

/-- **The bounds on the code,** for classical adversaries that call SHA-512, as a random oracle on byte strings, n times.
They hold for an identifier that the verifier derived itself. By the digest they take ring-LWE, EUF-CMA and three times 2^-276 a key, where each
tester asks for n + 32,768 samples at most and each forger makes as many streams. By extraction they hold for each fixed
table of streams, which the forger holds, and take EUF-CMA alone. Each reduction registers the list with 2^24 calls. The
forgers by extraction and the first testers decode one list, in under 2^106 gates and 2^52 bits. The one form that does
not pays the error U times. -/
def Bound : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block],
  let Γ := mldsa65 real b
  (∀ A : OnBytes (digested b) U Play, (∀ pk, (A pk).Calls (·.isRight) n) →
    let names := Aggregate.Registered.Claim.places; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let test u good r := Lazy.mix flatRing r (Streams.written Aggregate.Flat.Ring.source
      (Lazy.tester entries names (reading A) (aim u) (· = u) good))
    let uf (u : Fin U) := Γ.euf .closed (Lazy.forger entries names (reading A) (aim u) (· = u) u)
    (onBytes code id A ≤
      error suite n + ∑ u, (∑ r, Lazy.lwe flatRing (test u (system suite).rel r) + uf u + 3 / 2 ^ 276)) ∧
    (onBytes code id A ≤ ∑ u, (∑ r, Lazy.lwe flatRing (test u ⊤ r) + uf u + (error suite n + 3 / 2 ^ 276))) ∧
    ∀ u, (∀ good r, (test u good r).Calls (fun _ => true) (n + 32768)) ∧
      ∀ pk k, (Lazy.forging entries names (reading A) (aim u) (· = u) u pk k).Calls (·.isRight) (n + 32768)) ∧
  ∀ T (A : OnBytes (extracted b T) U Play), (∀ pk, (A pk).Calls (·.isRight) n) → onBytes code (withStreams T) A ≤
    error suite n + ∑ u, Γ.euf .closed (forger (fixed T A).machine (fun _ => ()) (· = u) u)
/-- **The bound by extraction with all of SHA-512 random.** Each forger draws the table of streams whole,
2^79.4 bytes, beside the function on all other byte strings. No lemma draws either on demand. -/
def Averaged : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block] (A : OnBytes (digested b) U Play),
  (∀ pk, (A pk).Calls (·.isRight) n) → onBytes code id A ≤ error suite n + ∑ u, (mldsa65 real b).euf .closed
    (drawing fun T => forger (fixed T (A.moved id _)).machine (fun _ => ()) (· = u) u)
/-- **Extraction.** After n classical calls, under each table of streams, the code accepts with a chance of at most the error unless
the set indices lie in the list and hold present keys with distinct addresses, and the model's extractor reads from the
log digits that give each a signature on the message and open the digest. The model's check includes the registration.
A may make keys and signatures itself, since these call no SHA-512.
The calls of provers count among the n, and Verifies makes the returned indices the set ones. The code derives the
identifier in the same run. -/
def Counted : Prop := ∀ n T [Fintype (In suite)] [Fintype (Slice U8)] [Fintype Block]
  (A : Prog (Slice U8) (fun _ => Block) Play), A.Calls (fun _ => true) n →
  missed (w := 216) (cells suite tag) T code (fun y => (system suite).verify (pairsOf T, y.read.1) y.read.2)
    (fun y log => y.read.1.Sized ∧ y.read.1.Holds (pairsOf T) ((system suite).extract log (pairsOf T, y.read.1) y.read.2)) A ≤
    error suite n

end Refine.FlatRegistered.Listed
