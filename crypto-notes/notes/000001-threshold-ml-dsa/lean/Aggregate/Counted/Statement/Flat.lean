import Aggregate.Counted.Statement
import Aggregate.Flat.Statement
/-! # Flat Moraine at 142 bits a round, with counted reductions

The bound of `Aggregate.Flat.ClassicalBound`, with programs of the step machine for its forgers. The game and its limits are
those of `Aggregate.Flat.Statement`: the proof's hash is a random oracle on cells, SHAKE is the real function, and signers
run the hedged Sign_internal on any string. EUF-CMA is read against programs of the adversary's length and time plus those
stated here. The stated length leaves out the text of the lent routines, whose tables have some 400,000 entries.

**The extractor.** Where two logged cells of one label share a digest, the model's extractor picks one by choice. The error pays
for that event once, so the bound is stated for each extractor that agrees with the model's on logs with no such clash and gives strings of at most 3,309 bytes.

**What the prices must cover.** They are set by hand, in gates, and make up nearly all of the count: Lean counts under 2^69 of the
fixed 2^97 steps itself. A price is read as one step for a gate, while a step of code may take more than one gate. Key generation
and signing run FIPS 204 under the bound `b` on loops. The check tests sizes, expands each key within 1,024 draws for each entry of its matrix, hashes the
messages and runs the rounds, whose sums as they are written take about 2^58 gates. The extractor indexes the log by the
digests, replays the check, reads at most 2^26 rows, runs the list decoder, whose products stay under 2^95 gates (`Flat.Decoded`,
`Decode.Written`), and makes fewer than 4,096 tests of the circuit. No theorem ties a price to these counts. At 2^64 calls the log
holds about 2^77 bits and the decoder up to 2^52, with access at the cost of an address. -/
noncomputable section
namespace Aggregate.Forgers
open Classical Common Cost Form Fips204 Aggregate.Flat
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell Sorts)
open Cost.Data (code)

/-! ## The form with any extractor -/
/-- An extractor on one copy of the hash. It reads the log of classical calls and a database, as `Flat.extract` does. -/
abbrev Extractor := (Cell Reader.Srt → Option Reader.Val) → (Cell Reader.Srt → Option Reader.Val) → Claim → List Word → ℕ → Bytes
/-- It is the model's where no two cells of one label share a digest, and it gives strings of at most 3,309 bytes. -/
def Agrees (e : Extractor) : Prop := (∀ R D x π, ¬ plain.game.system.sys.ST D → e R D x π = extract R D x π) ∧
  ∀ R D x π i, (e R D x π i).length ≤ 3309
/-- The form of `Aggregate.Flat` with the extractor `e`. The check, and so the game, stay the same (`Witness.sameGame`). -/
def formBy (e : Extractor) (b : Bound) : Form (mldsa65 real b) (noDigest Bytes) := { form b with
  proof := (Outer.Check.named { core with extract := e } Claim.hashes Reader.cv).system
  digest := fun x sig e => sig (sInf {i | i ∈ Claim.signers x ∧ (Claim.key x i, Claim.message x i) = e}) }

/-! ## Codes -/
instance {N : ℕ} : Data (Iop.CompileOuter.Words N) := ⟨fun w => code w.1⟩
instance {T : Sorts} [Data T.Row] [Data T.Dig] [Data T.Keys] [Data T.CV] [Data T.Msg] : Data (Cell T) := ⟨fun
  | .leaf t i r => code (0, t, i, r) | .node p l r => code (1, p.tree, p.height, p.index, l, r)
  | .keys l => code (2, l) | .round c i v m => code (3, c, i, v, m)⟩
variable {e : Extractor} {b : Bound}
instance : Data (mldsa65 real b).PK := inferInstanceAs (Data Bytes)
instance : Data (mldsa65 real b).SK := inferInstanceAs (Data Bytes)
instance : Data (mldsa65 real b).Sig := inferInstanceAs (Data Bytes)
instance : Nonempty (mldsa65 real b).PK := inferInstanceAs (Nonempty Bytes)
instance : Nonempty (mldsa65 real b).SK := inferInstanceAs (Nonempty Bytes)
instance : Data (formBy e b).proof.In :=
  inferInstanceAs (Data (Option (Fin 8 → Word) × Cell (Outer.Named Reader.Srt (Fin 8 → Word))))
instance : Data (formBy e b).proof.Out := inferInstanceAs (Data (Fin 110 → Word))
instance : Unique (formBy e b).Salt := inferInstanceAs (Unique Unit)

/-- The adversary's output: the keys, the signers' indices with their strings, the choice of parameters and the proof. -/
abbrev Said := List Bytes × List (ℕ × Bytes) × Bool × List Word
/-- The list has at most 1,024 keys of 1,952 bytes, and ExpandA ends on each within 1,024 draws for each entry of the matrix. The code refuses other lists. -/
def Held (keys : List Bytes) : Prop := keys.length ≤ 1024 ∧ (∀ pk ∈ keys, pk.length = 1952) ∧
  ∀ pk ∈ keys, (expandA ml65 real { Bound.least with ntt := 1024 } (pkDecode ml65 pk).1).isSome
/-- The claim that an output makes. A refused list leaves an empty claim. -/
def claimed (y : Said) : Claim := if Held y.1 then
  ⟨y.1, (y.2.1.map Prod.fst).toFinset, fun i => (y.2.1.lookup i).getD [], y.2.2.1⟩ else ⟨[], ∅, fun _ => [], y.2.2.1⟩
/-- The claim and the proof. -/
def said (e : Extractor) (b : Bound) (y : Said) : (formBy e b).Sub × (formBy e b).proof.Pf := (claimed y, y.2.2.2)

/-- **The bound.** The programs are fixed before the extractor, the bound on loops, the prices and the adversary. Codes fit, and
each program has the advantage of the forger that `Aggregate.Statement` writes out. -/
def FlatBound : Prop := (Agrees extract ∧ ∀ b, formBy extract b = form b) ∧
  ∀ U, ∃ M : Fin U → Reduction, (∀ u, (M u).size ≤ 2 ^ 11 + 2 ^ 4 * U.size) ∧ ∀ e b, Agrees e → Fits (said e b) 2048 (2 ^ 25) (2 ^ 13) ∧
    ∀ p x (B : Player (formBy e b) U Said), Capped B x → let uf u := (mldsa65 real b).euf .closed (around (said e b) p (M u) B)
      (∀ u, Runs (said e b) p (M u) B (steps p U 2048 (2 ^ 25) (2 ^ 13) x) ∧
        uf u = (mldsa65 real b).euf .closed (forger (rival (said e b) B).machine (fun _ => ()) (· = u) u)) ∧
      advantage (rival (said e b) B).machine ≤ error x.n + ∑ u, uf u
/-- The bounds on loops at which the prices are set: 1,024 draws for an entry of the matrix, 1,000 passes of the signer, 221 bytes for SampleInBall and 481 bytes for RejBoundedPoly. -/
def priced : Bound := { Bound.least with ntt := 1024, tries := 1000 }
/-- Prices by hand: 2^18 for a Keccak permutation, 2^28 for ExpandA or a pass, 2^64 for the check, 2^95 for the decoder's products
and under 2^70 for its tests and lookups. -/
def prices (request : ℕ) : Prices := ⟨2 ^ 13, 2 ^ 30, 2 ^ 39, 2 ^ 64, 2 ^ 96, 2 ^ 12, 2 ^ 4, request⟩
/-- At these prices, 1,024 honest keys and an output of 2^32 bits, a program takes 2^97 steps, 2^40 for each request or
corruption, 2^18 for each call of the hash, 2^7 for each bit that the adversary sends and 2^12 more for each bit of a request,
beside the price `ζ` of each request below. -/
def rounded (ζ : ℕ) (x : Caps) : ℕ := 2 ^ 97 + x.q * 2 ^ 40 + x.k * ζ + x.n * 2 ^ 18 + x.t * 2 ^ 7 + x.m * 2 ^ 12
/-- The rounded count holds. With 2^64 calls of the hash, it is 2^98 for 2^56 requests in all and moves of 2^11 bits, 2^105 for
2^64 requests in all and moves of 2^20 bits, and 2^115 for 2^64 requests under each key and moves of 2^20 bits. With 2^120 calls
of 2^11 bits and no request it is 2^140, in steps and with a free memory of 2^134 bits. There the steps of code pass 2^134, so the
count in gates is larger. Each bit of a call is charged, while an attacker that keeps the state after a prefix pays about one
block for a long call. For such calls the factor is larger. At zero prices the fixed part is under 2^69. -/
def Steps : Prop := (∀ ζ x, x.o ≤ 2 ^ 32 → steps (prices ζ) 1024 2048 (2 ^ 25) (2 ^ 13) x ≤ rounded ζ x) ∧
  rounded 0 ⟨2 ^ 56, 2 ^ 56, 2 ^ 64, 2 ^ 76, 0, 2 ^ 67⟩ ≤ 2 ^ 98 ∧ rounded 0 ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 85, 0, 2 ^ 84⟩ ≤ 2 ^ 105 ∧
  rounded 0 ⟨2 ^ 74, 2 ^ 64, 2 ^ 64, 2 ^ 95, 0, 2 ^ 94⟩ ≤ 2 ^ 115 ∧ rounded 0 ⟨0, 0, 2 ^ 120, 2 ^ 131, 0, 0⟩ ≤ 2 ^ 140 ∧
  steps ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 1024 2048 (2 ^ 25) (2 ^ 13) ⟨0, 0, 0, 0, 2 ^ 32, 0⟩ ≤ 2 ^ 69
/-- **The bound at the prices,** for 1,024 honest keys. Codes fit, and each program has the advantage of the written forger. -/
def Priced : Prop := ∃ M : Fin 1024 → Reduction, (∀ u, (M u).size ≤ 2 ^ 12) ∧ ∀ e, Agrees e →
  Fits (said e priced) 2048 (2 ^ 25) (2 ^ 13) ∧ ∀ ζ x (B : Player (formBy e priced) 1024 Said), Capped B x → x.o ≤ 2 ^ 32 →
    let uf u := (mldsa65 real priced).euf .closed (around (said e priced) (prices ζ) (M u) B)
    (∀ u, Runs (said e priced) (prices ζ) (M u) B (rounded ζ x) ∧
      uf u = (mldsa65 real priced).euf .closed (forger (rival (said e priced) B).machine (fun _ => ()) (· = u) u)) ∧
    advantage (rival (said e priced) B).machine ≤ error x.n + ∑ u, uf u
end Aggregate.Forgers
