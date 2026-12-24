import Aggregate.Counted.Statement.Flat
import Aggregate.Counted.Statement.Planted
import Aggregate.Flat.Statement.Digest
import Aggregate.Flat3.Statement
/-! # Flat Moraine with a digest, with counted reductions

The bounds of `Aggregate.Flat.DigestOnDemand`, at 142 and at 203 bits a round, with programs of the step machine for their forgers
and testers. The games and their limits are those of the two forms: the proof's hash is a random oracle on cells, the table of
streams is a second one, of which one read gives a whole stream, SHAKE is the real function, and signers run the hedged
Sign_internal on any string. EUF-CMA and ring-LWE (degree 4,096, modulus 2^41 - 1,318,911, no problem of ML-DSA-65) are read
against programs of the adversary's length and time plus those stated here. The stated length leaves out the text of the lent
routines. The bounds by extraction under a fixed table are not counted here.

**The extractor.** As for the form with no digest, the bounds are stated for each extractor that agrees with the model's on logs
where no two cells of one label share a digest. The test at a tester's end is a lent routine too. The bounds use two tests alone,
the relation and the test that always passes, and the count has content for these two.

**What the prices must cover.** They are set by hand, in gates, and no theorem ties them to a count. A price is read as one step for
a gate, while a step of code may take more than one gate. Lean counts under 2^69 of the fixed steps itself. Key generation, signing
and the check are as for the form with no digest, and the check also reads one stream for each signer. An entry takes under 2^21
random bits, one product in the ring and one pass over a stream. A forger ends with one decoding under its trapdoor. It does not
read the witness, and neither does a tester of the second bound (`Flat.Blind`), so a small price serves both. A tester of the first
bound indexes the log, runs the list decoder, whose products stay under 2^95 or 2^101 gates, and tests the relation, with the loops
of Verify_internal on the extracted signatures run to their end. At 2^64 calls the log holds about 2^77 bits, and at 2^64 reads the
kept coins hold about 2^86, with access at the cost of an address. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Fips204 Aggregate.Flat Digest.Family
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell Sorts)
open Cost.Data (code)
open Forgers (Signs priced)

/-! ## The systems with any extractor -/
/-- An extractor on one copy of the hash, from the log of classical calls and a database. -/
abbrev DigitReader (T : Sorts) := (Cell T → Option T.Val) → (Cell T → Option T.Val) → Table × Flat.Shown → List Word → ℕ → Digits flatRing
/-- The systems at 142 and at 203 bits with the extractor `e`. The checks stay the same. -/
def digestBy (e : DigitReader Reader.Srt) : ProofSystem (Table × Flat.Shown) :=
  (Outer.Check.named { digestCore with extract := e } (·.2.hashes) Reader.cv).system
@[inherit_doc digestBy] def wholeBy (e : DigitReader Flat3.Srt) : ProofSystem (Table × Flat.Shown) :=
  (Outer.Check.named { Flat3.core with extract := e } (·.2.hashes) Flat3.cv).system
/-- It is the model's where no two cells of one label share a digest. That event does not depend on the table. -/
def DigestAgrees (e : DigitReader Reader.Srt) : Prop :=
  ∀ R D x π, ¬ (withDigest 0).game.system.sys.ST D → e R D x π = digestCore.extract R D x π
@[inherit_doc DigestAgrees] def WholeAgrees (e : DigitReader Flat3.Srt) : Prop :=
  ∀ R D x π, ¬ (Flat3.gameAt 0).system.sys.ST D → e R D x π = Flat3.extract R D x π

/-! ## Codes and the setting -/
instance : Data (RP flatRing) := inferInstanceAs (Data (Fin 4096 → ZMod Ring.p))
instance (e) : Data (digestBy e).In := inferInstanceAs (Data (Option (Fin 8 → Word) × Cell (Outer.Named Reader.Srt (Fin 8 → Word))))
instance (e) : Data (digestBy e).Out := inferInstanceAs (Data (Fin 110 → Word))
instance (e) : Data (wholeBy e).In := inferInstanceAs (Data (Option (Fin 8 → Word) × Cell (Outer.Named Flat3.Srt (Fin 8 → Word))))
instance (e) : Data (wholeBy e).Out := inferInstanceAs (Data (Fin 216 → Word))
/-- An output with more than 1,024 signers is refused, as in the code. -/
def few (y : Forgers.Said) : Forgers.Said := if y.2.1.length ≤ 1024 then y else ([], [], y.2.2)
section
variable (b : Bound) (S : ProofSystem (Table × Flat.Shown)) (words : List Word → S.Pf) [Data S.In] [Data S.Out]
/-- The form read by its digest. The adversary's output is that of the form with no digest and the words of the digest. Lists are
refused as there (`Forgers.Held`). -/
def flatDigest : Setting where
  Γ := mldsa65 real b
  Place := Addr
  Y := Forgers.Said × List Word
  D := streamed
  F := byDigest b S
  P := Streams.pointwise Ring.source Addr
  names := Flat.Shown.places
  most := 1024
  addr := addr
  said y := ((⟨Forgers.claimed (few y.1), y.2⟩ : Flat.Shown), words y.1.2.2.2)
  cell := ‹Data S.In›
  value := ‹Data S.Out›
  entry := inferInstanceAs (Data Ring.Stream)
  list := inferInstanceAs (Data Empty)
  salt := inferInstanceAs (Data Unit)
instance : Data (flatDigest b S words).P.Secret := inferInstanceAs (Data (Fin 1 → Secret flatRing))
instance : Data (flatDigest b S words).P.Coins :=
  inferInstanceAs (Data ((Fin 1 → (Fin 1 → RP flatRing) × (Fin 1 → Coins flatRing 128)) × Ring.Stream))
/-- The tester against ring-LWE, which ends with the test `good`, and its samples. -/
abbrev ringTester (good : Table × Flat.Shown → S.Wit → Prop) (r : Fin flatRing.width) : Role (flatDigest b S words) :=
  tester (X := flatDigest b S words) (p := flatRing) Ring.source.write good r
@[inherit_doc ringTester] abbrev Samples := fun _ : Addr × Fin flatRing.width => (Fin flatRing.rank → RP flatRing) × RP flatRing
variable {b S words} {U : ℕ} (p : Prices) (M : Reduction) (B : Player (flatDigest b S words) U)
/-- The advantages of the programs around the player, against EUF-CMA and against ring-LWE. -/
def forging : ℝ := (mldsa65 real b).euf .closed (around (forger (flatDigest b S words)) p (Signs (mldsa65 real b)) M B)
@[inherit_doc forging] def testing (good : Table × Flat.Shown → S.Wit → Prop) (r : Fin flatRing.width) : ℝ :=
  Lazy.lwe flatRing (around (ringTester b S words good r) p Samples M B ())
/-- They are the advantages of the reductions that `Aggregate.Lazy` writes out, for key `u`. -/
def Forged (u : Fin U) : Prop := let X := flatDigest b S words
  forging p M B = X.Γ.euf .closed (Lazy.forger X.P X.names (reader B) (fun pk : Fin U → Bytes => addr (pk u)) (· = u) u)
@[inherit_doc Forged] def Tested (u : Fin U) (good : Table × Flat.Shown → S.Wit → Prop) : Prop := let X := flatDigest b S words
  ∀ r, testing p M B good r = Lazy.lwe flatRing (Lazy.mix flatRing r (Streams.written Ring.source
    (Lazy.tester X.P X.names (reader B) (fun pk : Fin U → Bytes => addr (pk u)) (· = u) good)))
variable (b S words) in
/-- The codes fit, for a check with at most `c` calls. -/
def Fitting (c : ℕ) : Prop := let X := flatDigest b S words
  X.Fits (2 ^ 22) c (2 ^ 25) (2 ^ 14) ∧ (forger X).Fits (2 ^ 22) (2 ^ 16) ∧ ∀ good r, (ringTester b S words good r).Fits (2 ^ 22) (2 ^ 16)
/-- The programs take at most `T` steps. -/
def Forges (T : ℕ) : Prop := Runs (forger (flatDigest b S words)) p Bytes (Signs (mldsa65 real b)) M B (2 ^ 22) (2 ^ 22) T
@[inherit_doc Forges] def Tests (good : Table × Flat.Shown → S.Wit → Prop) (T : ℕ) : Prop :=
  ∀ r, Runs (ringTester b S words good r) p Unit Samples M B 1 (2 ^ 22) T
end

/-! ## The claims -/
variable {ι : Type} (S : ι → ProofSystem (Table × Flat.Shown)) (words : ∀ e, List Word → (S e).Pf) [∀ e, Data (S e).In]
  [∀ e, Data (S e).Out] (ok : ι → Prop) (c : ℕ) (ε : ℕ → ℝ)
/-- **The two bounds by the digest,** for a check with at most `c` calls and the error `ε`. The programs are fixed before the extractor,
the bound on loops, the prices and the adversary. One program serves both kinds of tester, since the test at the end is lent.
Codes fit, and each program has the advantage of the reduction that `Aggregate.Lazy` writes out. -/
def ByDigest : Prop := ∀ U, ∃ M T : Fin U → Reduction,
  (∀ u, (M u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (T u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size) ∧ ∀ e b, ok e →
  Fitting b (S e) (words e) c ∧ ∀ p x (B : Player (flatDigest b (S e) (words e)) U), Capped B x →
    let cost m a := steps p U (2 ^ 22) c (2 ^ 25) (2 ^ 14) (2 ^ 16) m 1024 a x
    (∀ u, Forges p (M u) B (cost 0 x.k) ∧ (∀ good, Tests p (T u) B good (cost 1 0)) ∧
      Forged p (M u) B u ∧ ∀ good, Tested p (T u) B u good) ∧
    advantage (reader B).whole.machine ≤ ε x.n + ∑ u, (∑ r, testing p (T u) B (S e).rel r + forging p (M u) B + 1 / 2 ^ 276) ∧
    advantage (reader B).whole.machine ≤ ∑ u, (∑ r, testing p (T u) B ⊤ r + forging p (M u) B + (ε x.n + 1 / 2 ^ 276))
/-- **At 142 bits a round,** and **at 203 bits.** The model's extractor is one of those allowed, and gives the model's system. -/
def DigestBound : Prop := (DigestAgrees digestCore.extract ∧ digestBy digestCore.extract = digestSystem) ∧
  ByDigest digestBy (fun _ => id) DigestAgrees 2048 Flat.error
@[inherit_doc DigestBound] def WholeBound : Prop := (WholeAgrees Flat3.extract ∧ wholeBy Flat3.extract = Flat3.system) ∧
  ByDigest wholeBy (fun _ => id) WholeAgrees 4096 Flat3.error

/-- Prices by hand at the bounds `Forgers.priced`, as for the form with no digest, but with 2^14 for a value of the hash, and 2^33 for an entry. The end costs 2^44 with no
extraction, and 2^96 or 2^102 with it. -/
def digestPrices (decode request : ℕ) : Prices := ⟨⟨2 ^ 14, 2 ^ 30, 2 ^ 39, 2 ^ 64, decode, 2 ^ 12, 2 ^ 4, request⟩, 2 ^ 33⟩
/-- At these prices, 1,024 honest keys and an output of 2^32 bits, a program takes the price `d` of its end and 2^69 steps, 2^40 for
each request or corruption, 2^38 for each read of a stream, 2^19 for each call of the hash, 2^7 for each bit that the adversary
sends and 2^12 more for each bit of a request, beside the price `ζ` of each of its `a` calls below. These forms have no registration. -/
def digestRounded (d ζ a : ℕ) (x : Caps) : ℕ :=
  d + 2 ^ 69 + x.q * 2 ^ 40 + x.r * 2 ^ 38 + (x.n + x.g) * 2 ^ 19 + x.t * 2 ^ 7 + x.m * 2 ^ 12 + a * ζ
/-- The rounded count holds. With 2^64 reads, 2^64 calls of the hash and moves of 2^20 bits, it is 2^105 for 2^64 requests in all
and 2^115 for 2^64 requests under each key. With 2^170 calls of 1,500 bits, which hold a node of a tree (`Witness.nodeBits`), the
exact count is under 1.5 · 2^18 a call, where a block of SHA-512 takes about 2^18 gates. Each bit of a call is charged, while an attacker that keeps the state after a prefix pays about one block for a long call. For such
calls the factor is larger: about 2^8 for the first round at 1,024 signers, by code/calc/aggregate/reduction-costs.py. At zero prices the fixed part is under 2^69. -/
def DigestSteps : Prop := (∀ d ζ a x, ∀ c ≤ 4096, ∀ m ≤ 1, x.o ≤ 2 ^ 32 →
    steps (digestPrices d ζ) 1024 (2 ^ 22) c (2 ^ 25) (2 ^ 14) (2 ^ 16) m 1024 a x ≤ digestRounded d ζ (a + m * (x.r + 1024)) x) ∧
  digestRounded (2 ^ 102) 0 0 ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 86, 0, 0, 2 ^ 84⟩ ≤ 2 ^ 105 ∧
  digestRounded (2 ^ 102) 0 0 ⟨2 ^ 74, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 95, 0, 0, 2 ^ 94⟩ ≤ 2 ^ 115 ∧
  steps (digestPrices (2 ^ 102) 0) 1024 (2 ^ 22) 4096 (2 ^ 25) (2 ^ 14) (2 ^ 16) 1 1024 0
    ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 170, 2 ^ 170 * 1500 + 2 ^ 85, 2 ^ 32, 0, 2 ^ 84⟩ ≤ 2 ^ 170 * (3 * 2 ^ 17) ∧
  steps ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0⟩ 1024 (2 ^ 22) 4096 (2 ^ 25) (2 ^ 14) (2 ^ 16) 1 1024 0 ⟨0, 0, 0, 0, 0, 2 ^ 32, 0, 0⟩ ≤ 2 ^ 69
/-- The bounds at the prices, for 1,024 honest keys, where the decoder's end costs `d`. A forger asks for at most `k` signatures, and a
tester for at most `r + 1,024` samples. Codes fit, and each program has the advantage of the written reduction. -/
def PricedBy (d : ℕ) : Prop := ∃ M T : Fin 1024 → Reduction, (∀ u, (M u).size ≤ 2 ^ 14 ∧ (T u).size ≤ 2 ^ 14) ∧
  ∀ e, ok e → Fitting priced (S e) (words e) c ∧
  ∀ ζ x (B : Player (flatDigest priced (S e) (words e)) 1024), Capped B x → x.o ≤ 2 ^ 32 →
    let low := digestPrices (2 ^ 44) ζ; let high := digestPrices d ζ
    (∀ u, (Forges low (M u) B (digestRounded (2 ^ 44) ζ x.k x) ∧ Tests low (T u) B ⊤ (digestRounded (2 ^ 44) ζ (x.r + 1024) x) ∧
      Tests high (T u) B (S e).rel (digestRounded d ζ (x.r + 1024) x)) ∧
      Forged low (M u) B u ∧ Tested low (T u) B u ⊤ ∧ Tested high (T u) B u (S e).rel) ∧
    advantage (reader B).whole.machine ≤ ε x.n + ∑ u, (∑ r, testing high (T u) B (S e).rel r + forging low (M u) B + 1 / 2 ^ 276) ∧
    advantage (reader B).whole.machine ≤ ∑ u, (∑ r, testing low (T u) B ⊤ r + forging low (M u) B + (ε x.n + 1 / 2 ^ 276))
/-- **The bounds at the prices,** at 142 and at 203 bits a round. -/
def DigestPriced : Prop := PricedBy digestBy (fun _ => id) DigestAgrees 2048 Flat.error (2 ^ 96) ∧
  PricedBy wholeBy (fun _ => id) WholeAgrees 4096 Flat3.error (2 ^ 102)
end Aggregate.Planted
