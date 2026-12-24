import Aggregate.Counted.Statement.Flat
import Aggregate.Counted.Statement.Planted
import Aggregate.Built.Statement.OnRequest
import Aggregate.Outer.Statement.Solver
/-! # Two-layer Moraine, with counted reductions

The bound of `Aggregate.Built.OnDemand`, with programs of the step machine for its forgers, testers and players. The game and
its limits are those of `Aggregate.Built.Statement` with salts on request, on the lists that `Expands` admits: the outer hash is a random oracle on cells, the table
of streams and the salt hash are two more, SHAKE is the real function, and signers run the hedged Sign_internal on any string.
EUF-CMA, the digest's Module-LWE and the inner game are read against programs of the adversary's length and time plus those
stated here. The stated length leaves out the text of the lent routines, which holds the tables of the systems. The inner game
stays an assumption on the fixed inner hash, with no reduction, and it has content only at the built fields, which are members of
the family (`Layers.Witness.members`).

**What is not counted.** A registration answers with the salt alone. The rest of its work is public and falls on the adversary:
2^22 rows a shard (2^46.9 gates for 1,024 keys on the ring digest and 2^50.4 for four shards, by code/calc/aggregate/reduction-costs.py), and one read for each
key. A player makes the keys and one address before
its program runs, and reads the output and the words after it (`said`, `back`). These stages lie outside `Runs` and cost under 2^45
at the prices. On the module digest the verifier's default build refuses a key whose ExpandA needs over 336 draws for an entry. Otherwise the verifier's
registration has no bound on the draws of ExpandA, so it takes lists that the claims empty, and wins on
such lists are not counted. A seed needs over 1,024 draws for some entry of its matrix with a chance under 2^-6800 if SHAKE128 is read as random, which is a
heuristic.

**The extractor.** Where two logged cells of one label share a digest, the model's extractor picks one by choice. With no such
clash the choice is unique (`Compile.UniqueStmt`). The error pays for that event once, so the bound is stated for each extractor that agrees with the model's on logs with no such clash.

**What the prices must cover.** They are set by hand, in gates, and make up nearly all of the count: Lean counts under 2^69 of the
fixed 2^97 steps itself. A price is read as one step for a gate, while a step of code may take more than one gate. Key generation
and signing are as for the flat form. The check tests sizes, expands each listed key within `v` draws for each entry of its matrix, computes the commitment of
registration again from the list, its streams and its salt, finds the list in the record of registrations and runs the outer
verifier, whose sums have up to 2^49 terms as they are written. An entry takes 2^20 coins, at most 64 products of degree 256 and one pass over a stream. Each program ends with the
extractor: it indexes the log, replays the check and runs the list decoder, whose products stay under 2^95 gates
(`Decode.Written`), with fewer than 4,096 tests of the relation. A forger then decodes one digest, a tester tests the relation,
and a player writes 2^22 words. The root, the hash of messages, the keys and matrices of the systems and the places of digest
words are free fields of `F₀`. The lent routines run them, so the prices have content only at the built ones. No theorem ties a
price to these counts. At 2^64 calls the log holds about 2^77 bits, at 2^64 reads the coins of the entries about 2^84, and the
decoder up to 2^52, with access at the cost of an address. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Digest.Family
open Fips204 (real Bound expandA ml65 pkDecode)
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr SName bitsOfK)
open Aggregate.Iop.Fields (K word)
open Cost.Data (code)
open Forgers (Signs)

/-! ## The shape of the bound -/
/-- The first 2^22 entries of a table as words, and the table of a list of words. -/
def wordsOfTable (w : ℕ → K) : List Word := (List.range (2 ^ 22)).map fun i => (bitsOfK (w i)).toFin
@[inherit_doc wordsOfTable] def tableOfWords (l : List Word) (i : ℕ) : K := word (l.getD i 0).val
/-- What a player calls: salts and entries. What a tester calls: samples. -/
abbrev Asked (X : Setting) := Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry
@[inherit_doc Asked] abbrev Sampled (X : Setting) (q : Params) := fun _ : X.Place × Fin q.width => (Fin q.rank → RP q) × RP q
section
variable {X : Setting} [Data X.P.Secret] [Data X.P.Coins] (q : Params) [Data (RP q)] (write : X.D.Entry → KeyMatrix q → X.D.Entry)
  (shown : X.F.proof.Wit → List Word) (back : List Word → X.F.proof.Wit) {U : ℕ} (p : Prices)
/-- The player of `Plays`: it makes the keys, names the address of key `u`, and runs the program `M`. -/
def staged (M : Reduction) (B : Player X U) (u : Fin U) : X.F.Player (Option X.F.Candidate) :=
  ⟨_, do let keys ← each U fun _ => X.Γ.keygen; pure (X.addr (keys u).1, keys), fun keys _ T s₀ =>
    if h : ∀ i, (code (keys i)).size ≤ 2 ^ 20 then (Option.map fun z => ⟨(X.said z.1).1, back z.2.1, z.2.2⟩) <$>
      (around (player shown) p (Asked X) M B ((⟨keys, h⟩ : Keys X U (2 ^ 20)), s₀)).via (Lazy.given T) else pure none⟩
/-- Around the player `B`, the forgers `M`, testers `T` and players `Z` take at most `cost m a` steps, at `m` calls below for an
entry and `a` for requests or salts. Each has the advantage of the reduction that `Aggregate.Lazy` writes out, and these
advantages bound the adversary's beside the error `ε`. -/
def Bounded (M T Z : Fin U → Reduction) (cost : ℕ → ℕ → ℕ) (ε : ℝ) (x : Caps) (B : Player X U) : Prop :=
  let test r := tester write X.F.proof.rel r
  let aim (u : Fin U) (pk : Fin U → X.Γ.PK) := X.addr (pk u)
  let uf u := X.Γ.euf .closed (around (forger X) p (Signs X.Γ) (M u) B)
  let lwe u r := Lazy.lwe q (around (test r) p (Sampled X q) (T u) B ())
  let won u := inner (staged shown back p (Z u) B u)
  (∀ u, (Runs (forger X) p X.Γ.PK (Signs X.Γ) (M u) B (2 ^ 20) (2 ^ 20) (cost 0 x.k) ∧
      uf u = X.Γ.euf .closed (Lazy.forger X.P X.names (reader B) (aim u) (· = u) u)) ∧
    (∀ r, Runs (test r) p Unit (Sampled X q) (T u) B 1 (2 ^ 20) (cost q.width 0) ∧ lwe u r =
      Lazy.lwe q (Lazy.mix q r (rewritten write (Lazy.tester X.P X.names (reader B) (aim u) (· = u) X.F.proof.rel)))) ∧
    Runs (player shown) p (Keys X U (2 ^ 20) × X.F.Salt) (Asked X) (Z u) B ((U + 2) * (2 ^ 20 + 1)) (2 ^ 20) (cost 1 x.g) ∧
      won u = inner (Lazy.player X.names (reader B) (aim u) (· = u))) ∧
  advantage (reader B).whole.machine ≤ ε + ∑ u, (∑ r, lwe u r + uf u + won u)
end
/-- Prices by hand at `Forgers.priced` and 1,024 draws for an entry of the matrix at registration: as for the flat form, with 2^74 for the check and 2^34 for
an entry. -/
def layerPrices (request : ℕ) : Prices := ⟨{ Forgers.prices request with check := 2 ^ 74 }, 2 ^ 34⟩
/-- At these prices, up to 16,384 honest keys and an output of 2^32 bits, a program takes 2^97 steps, 2^40 for each request or
corruption, 2^37 for each read of a stream, 2^18 for each call of the outer hash, registration or call of the salt hash, 2^7 for
each bit that the adversary sends and 2^12 more for a bit of a request, beside the price `ζ` of each call below. -/
def layerRounded (ζ L : ℕ) (x : Caps) (m a : ℕ) : ℕ :=
  2 ^ 97 + x.q * 2 ^ 40 + x.r * 2 ^ 37 + (x.n + x.g) * 2 ^ 18 + x.t * 2 ^ 7 + x.m * 2 ^ 12 + (a + m * (x.r + L)) * ζ
section
variable {ι : Type*} (X : ι → Setting) (good : ι → Prop) [∀ i, Data (X i).P.Secret] [∀ i, Data (X i).P.Coins] (q : Params) [Data (RP q)]
  (write : ∀ i, (X i).D.Entry → KeyMatrix q → (X i).D.Entry) (shown : ∀ i, (X i).F.proof.Wit → List Word)
  (back : ∀ i, List Word → (X i).F.proof.Wit)
/-- The codes of the setting and of the three roles fit: 2^20 bits for keys, entries, coins and samples, and 2^13 for values and salts. -/
def AllFit (c : ℕ) (i : ι) : Prop := (X i).Fits (2 ^ 20) c (2 ^ 25) (2 ^ 13) ∧ (forger (X i)).Fits (2 ^ 20) (2 ^ 29) ∧
  (∀ r, (tester (X := X i) (write i) (X i).F.proof.rel r).Fits (2 ^ 20) (2 ^ 29)) ∧ (player (shown i)).Fits (2 ^ 20) (2 ^ 29)
/-- **The bound with three kinds of program,** for the members of a family that meet `good`, a check with at most `c` calls and the
error `ε`. The programs are fixed before the member, the prices and the adversary, and the codes fit. -/
def ThreePrograms (c : ℕ) (ε : ℕ → ℝ) : Prop := ∀ U, ∃ M T Z : Fin U → Reduction,
  (∀ u, (M u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (T u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (Z u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size) ∧
  ∀ i, good i → AllFit X q write shown c i ∧ ∀ p x (B : Player (X i) U), Capped B x → Bounded q (write i) (shown i) (back i) p M T Z
    (fun m a => steps p U (2 ^ 20) c (2 ^ 25) (2 ^ 13) (2 ^ 29) m (X i).most a x) (ε x.n) x B
/-- **The same at the prices,** for up to 16,384 honest keys and outputs of 2^32 bits. -/
def ThreePriced (c : ℕ) (ε : ℕ → ℝ) : Prop := ∀ U ≤ 16384, ∃ M T Z : Fin U → Reduction,
  (∀ u, (M u).size ≤ 2 ^ 14 ∧ (T u).size ≤ 2 ^ 14 ∧ (Z u).size ≤ 2 ^ 14) ∧
  ∀ i ζ x (B : Player (X i) U), good i → Capped B x → x.o ≤ 2 ^ 32 → AllFit X q write shown c i ∧
    Bounded q (write i) (shown i) (back i) (layerPrices ζ) M T Z (layerRounded ζ (X i).most x) (ε x.n) x B
end

/-! ## Extractors and lists -/
/-- An extractor on one copy of the outer hash. It reads the log of classical calls and a database. -/
abbrev Reading (Stmt : Type) := (Cell Reader.Srt → Option Reader.Val) → (Cell Reader.Srt → Option Reader.Val) → Stmt → Unit → ℕ → K
/-- It is the model's where no two cells of one label share a digest, and its tables are zero from 2^22 on. The event is that of
`Forgers.Agrees`, since the systems read digests and chaining values alike. -/
def Follows {Stmt : Type} (model e : Reading Stmt) : Prop :=
  (∀ R D x π, ¬ Flat.plain.game.system.sys.ST D → e R D x π = model R D x π) ∧ ∀ R D x π i, 2 ^ 22 ≤ i → e R D x π i = 0
/-- The list has at most `n` keys of 1,952 bytes with weights of 64 bits, and ExpandA ends on each within `v` draws for each entry of the matrix. Registration
refuses longer lists and other keys, the code holds a weight in one word, and section 5 of specs/moraine-two-layer.md lets it bound the draws. -/
def Expands (v n : ℕ) (l : Lst) : Prop := l.length ≤ n ∧ (∀ e ∈ l, e.1.length = 1952 ∧ e.2 < 2 ^ 64) ∧
  ∀ e ∈ l, (expandA ml65 real { Bound.least with ntt := v } (pkDecode ml65 e.1).1).isSome

/-! ## The built scheme -/
instance : Data SName := ⟨fun s => code s.1⟩
instance : Data (RP module) := inferInstanceAs (Data (Fin 256 → ZMod Digest.P))
/-- The adversary's output: the list with weights, its salt, the shown commitment, lists of pairs or one message, and the bytes. -/
abbrev Handed := Lst × Iop.KeyLists.Salt × Words Reader.Nw × (List (List (ℕ × Bytes)) ⊕ Bytes) × Bytes
/-- The free fields, the extractor, the signers' bounds on loops and registration's bound on draws. -/
structure Layered where (F₀ : Iop.Mod.Scheme.Fixed Reader.Nw) (e : Reading Outer.Claim) (b : Bound) (v : ℕ)
/-- The fields with the list decoder at Koetter's interpolation. -/
abbrev Layered.fixed (i : Layered) := Iop.Mod.Scheme.closedForm i.F₀ Outer.koetter
/-- The built scheme with the extractor `e`. The check and the relation, and so the game and the inner game, stay the same. -/
def Layered.form (i : Layered) : Form (mldsa65 real i.b) (moduleDigest Addr) := { Built.form i.fixed i.b Built.onRequest with
  proof := (Outer.Check.keyed { Outer.core i.fixed with extract := i.e } Reader.cv).system
  digest := (Built.form i.fixed i.b Built.onRequest).digest }
/-- The scheme on the wire. A refused list leaves an empty list and no bytes. -/
def twoLayer (i : Layered) : Setting where
  Γ := mldsa65 real i.b
  Place := Addr
  Y := Handed
  D := moduleDigest Addr
  F := i.form
  P := Lazy.streams Addr
  names := Built.named
  most := 16129
  addr := Iop.KeyLists.addr
  said y := ((⟨if Expands i.v 16128 y.1 then y.1 else [], y.2.1, y.2.2.1, y.2.2.2.1.elim .each .one,
    if Expands i.v 16128 y.1 then y.2.2.2.2 else []⟩ : Built.Sub), ())
  cell := inferInstanceAs (Data (Option (Fin 8 → Word) × Cell Reader.Srt))
  value := inferInstanceAs (Data (Fin 110 → Word))
  entry := inferInstanceAs (Data Digest.Stream)
  list := inferInstanceAs (Data (Lst ⊕ SName))
  salt := inferInstanceAs (Data Iop.KeyLists.Salt)
  someOut := ⟨([], 0, Reader.cut [], .inr [], [])⟩
instance (i) : Data (twoLayer i).P.Secret := inferInstanceAs (Data (Fin 2 → Secret module))
instance (i) : Data (twoLayer i).P.Coins :=
  inferInstanceAs (Data ((Fin 2 → (Fin 16 → RP module) × (Fin 2 → Coins module 6)) × Digest.Stream))
/-- The extractor follows the model's. -/
def Layered.Good (i : Layered) : Prop := Follows (Outer.core i.fixed).extract i.e
/-- **The bound for two layers.** For each key there are two testers against Module-LWE, one forger and one player. The model's
own extractor is one of those that follow it, and gives the form of `Aggregate.Built`. -/
def TwoLayerBound : Prop := (∀ i : Layered, i.e = (Outer.core i.fixed).extract → i.Good ∧ i.form = Built.form i.fixed i.b Built.onRequest) ∧
  ThreePrograms twoLayer Layered.Good module (fun _ => Digest.plant) (fun _ => wordsOfTable) (fun _ => tableOfWords) 1692 Outer.error
/-- **The bound at the prices.** -/
def TwoLayerPriced : Prop := ThreePriced twoLayer (fun i => i.Good ∧ i.b = Forgers.priced ∧ i.v = 1024) module (fun _ => Digest.plant)
  (fun _ => wordsOfTable) (fun _ => tableOfWords) 1692 Outer.error

/-- The rounded count holds. With 2^64 reads, 2^64 calls of each hash and moves of 2^20 bits, it is 2^105 for 2^64 requests in all,
2^115 for 2^64 requests under each of 1,024 keys, and 2^119 under each of 16,384. With 2^128 calls of each hash, of 2^11 bits each, it
is 2^149. Each bit of a call is charged, while an attacker that keeps the state after a prefix pays about one block for a long call. For such
calls the factor is larger: 2^157 or more for the salt hash on full lists. One registration of a full list, with 2^28 bits, costs 2^36. At zero prices the fixed part is under 2^69. -/
def LayerSteps : Prop := (∀ ζ x a, ∀ U ≤ 16384, ∀ c ≤ 2048, ∀ m ≤ 2, ∀ L ≤ 16385, x.o ≤ 2 ^ 32 →
    steps (layerPrices ζ) U (2 ^ 20) c (2 ^ 25) (2 ^ 13) (2 ^ 29) m L a x ≤ layerRounded ζ L x m a) ∧
  layerRounded 0 0 ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 86, 0, 2 ^ 64, 2 ^ 84⟩ 0 0 ≤ 2 ^ 105 ∧
  layerRounded 0 0 ⟨2 ^ 74, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 95, 0, 2 ^ 64, 2 ^ 94⟩ 0 0 ≤ 2 ^ 115 ∧
  layerRounded 0 0 ⟨2 ^ 78, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 99, 0, 2 ^ 64, 2 ^ 98⟩ 0 0 ≤ 2 ^ 119 ∧
  layerRounded 0 0 ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 128, 2 ^ 141, 0, 2 ^ 128, 2 ^ 84⟩ 0 0 ≤ 2 ^ 149 ∧
  layerRounded 0 0 ⟨0, 0, 0, 0, 2 ^ 28, 0, 1, 0⟩ 0 0 ≤ 2 ^ 97 + 2 ^ 36 ∧
  steps ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0⟩ 16384 (2 ^ 20) 2048 (2 ^ 25) (2 ^ 13) (2 ^ 29) 2 16385 0 ⟨0, 0, 0, 0, 0, 2 ^ 32, 0, 0⟩ ≤ 2 ^ 69
end Aggregate.Planted
