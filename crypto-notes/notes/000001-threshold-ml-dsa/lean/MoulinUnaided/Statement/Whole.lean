import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Flat.MarkClaims
import MoulinUnaided.Whole.Consistent
import MoulinUnaided.Whole.KeyOnly
import MoulinUnaided.Whole.Solvers
import MoulinUnaided.Whole.Strong
import MoulinUnaided.Witness.WholePaths
import MoulinUnaided.Witness.WholePremises
/-! # The whole protocol in one game

**The game.** The adversary is the coordinator and the network. It
registers committees as bytes at any time, with fewer than T corrupt
parties in each, and no honest party is corrupted later. It starts
honest parties on key generation, batches, resharing and requests, and
answers each of their messages as it likes. Honest parties run the
protocol's code: long-term keys of a key encapsulation scheme,
pairwise keys, echo tags, encryption and zero-shares from a PRF, fresh
uniform nonces, digests from a hash, coin tosses from commitments and
G, the reference string from G, the lattice engine on the programs
that make the key of FIPS 204 and the nonces, the final check, share
conversion, loading, one-time MACs and the four online rounds. H,
SHAKE128 and G are random oracles, which a quantum adversary queries
in superposition. The encapsulation scheme is any code with no draws
that gives an empty ciphertext and the key 0 under an empty key, makes
no call there or on an empty ciphertext, and calls only the points
that ML-KEM reads on H and SHAKE128, and the hash and the PRF are
fixed functions. Where a real tag passes that an ideal one refuses, or
two digests collide, the adversary wins at once.

**The win.** A message counts as signed once each honest signer of
one request has sent its first online message on the same view.
The adversary wins by a decoded signature on any other message
that the verifier accepts under a key that an honest party stored,
or by a short preimage of that key. The game's verifier leaves out
the limit on hints, which only helps the forger.

**Places.** A key generation starts only if the first honest party of
its committee stands at one of a set of places that is fixed before the
game and has no place past 126. The bound pays the engine's and the
signer's terms once for each place. So committees that are fixed ahead
cost one place each at most, and committees that are named during the
game cost T places, or 127 for all thresholds. A key generation at
T = N = 128 whose only honest party is the last is left out.

**The bound** is a sum of named advantages of solvers, each of which runs the adversary
once. No claim bounds an advantage, and none counts running time. Five points bear on the
solvers' cost, and no claim proves them. The first two rest on
proofs/moulin-unaided-engine.md (Lemma 10 and Lemma 1(b)), and the last three are premises.
The solvers draw from exact distributions. The engine's solvers draw the first honest
party's shares uniformly among those that keep each product exact and each opened value
true, and the sampler for this is given in the proof of that Lemma 1(b) alone. The setup
holds a committee for each byte string and each pattern of corrupt parties, and a program
keeps only those that are registered. Stored shares are numbered by a fixed surjection from
the naturals, and the game takes one number for each share. Each solver below the layer for
coins draws at its first step a matrix and a trapdoor for each name and commitment keys for
each moment, about 2^62 bits of each kind, and a program draws them as they are read.

**Differences from the specification.**
* Commitments are lattice commitments with keys from G, where
  the specification has hash commitments. They bring one more
  module-LWE term, whose instance security/margins.md prices.
* Nonces are listed with the first messages, and there is no round 0.
* A party's coins come from G under keys that it draws, for any assignment of draws
  to at most 2^100 keys, and not from the PRF under a long-term key. A stored share
  keeps the pairwise keys of its session, where the specification derives new ones.
* Loading, the shares of s1, share conversion and the online messages are
  padded. The adversary names the pad of the engine's key step. The openings
  of the programs, the nonce shares, revealed values and check shares are
  not padded. The streams of loading read the session's name alone.
* The digest takes neither the hash of the Lagrange weights, nor that of the weights of share conversion,
  nor the pick.
* The committee of the key fixes the parameter row, for
  signing sets of up to 32 or up to 128 parties. In the
  specification the size of the signing set selects it.
* Parties approve each run and message that the adversary names, tests
  on byte lengths and ranges are types, and a party whose test fails
  after the final check may be sent another reply. These add runs.
* Honest parties run only on committees with fewer than T corrupt parties, and their
  long-term keys exist from the start. The adversary plays their runs on other committees,
  by calls for the PRF on inputs outside the game. No claim shows that these calls suffice.
* Byte encodings are parameters that must be one to one, and no instance is shown to be the
  specification's. A padded message has the fixed length of 40,960 values. ML-KEM-1024 fits the form
  of the encapsulation scheme only with its matrix sampler cut at 448 rounds, and its rates of failure
  are not computed. ExpandA reads 1,344 bytes of each stream and fills with zeros, where the standard
  reads on. The two differ only if a stream under the seed of a key generation runs out, and no term
  here pays for the step to code that reads on (Fips204/Counters/Streams gives the rate 2^-1400).
* In a resharing, new parties commit under a second set of
keys with no seed, and a new party starts only on a stored share, which the specification does not test. This limit removes
runs, and we give no argument that it is harmless. Committees have another byte format, so the parser refuses those of the
specification. Order numbers, marks and key files are absent.
* Only the standard key with its two rows of parameters is covered, and neither the narrower dithers nor the lopsided key.
* Restarts, copied disks, erasure, progress and the naming of cheaters are left out.

**The size of the terms.** The first term, 2^-64.3 a place, does not lead at the caps. The sum over ciphertexts loses up to
64 bits for the encapsulation scheme, which is more than the 58.6 bits in gates by which security/margins.md (Table 3) puts ML-KEM-1024
above ML-DSA-65. The sums over runs and key sessions lose up to 67 bits for ring-LWE and 102 for module-LWE at one place, and
73.6 and 109 at 127 places. A classical search for a seed of 256 bits with 2^180 calls gives 2^-48.7 at the 2^32 ciphertexts
under one key of the witness, and 2^-18.7 at 2^62, which the caps allow. It leaves out the lattice problem. The bound has one advantage for each ciphertext under all keys, so the estimates for ML-KEM-1024 give 2^-8.3 at the 2^56 ciphertexts of the witness and 2^-0.3 at the cap of 2^64 (262.3 bits in gates, 2^18 gates a call), or 2^-16.6 and 2^-8.6 (252.6 bits, core-SVP, a call as one unit). By our estimate a quantum search at the caps gives
about 2^-50 for one ciphertext and a constant at 2^62. The signer's term is paid for each place and each key under the cap, which loses 23 bits at 2^23 keys and one place, and 30 at 127 places. The terms for the PRF are advantages under many keys with shared inputs,
where a search with 2^180 evaluations gives 2^-12 at 2^64 keys. The claims on cost count calls alone, one for each answer
whatever its size, and they are not composed with the layers for coins. The claims on consistency and on the strong form cap calls
and layers together at 2^258, and they have the factor 1.001 and a further term for the PRF. That the game answers oracle calls from tables
follows for forgery and shares from `Cheap`, by way of its rows. For consistency `Tables` states it of the game before its coins are
seeded, and the step to the seeded game is not claimed. For the copy of the strong form it is not stated. The paths that store a key or sign have no corrupt party, no witness shows the bound on
consistency to be small, and no control wins. -/
open _root_.Common Moulin.Engine Moulin.Proof Moulin.Proof.Box MoulinUnaided.KeyOnly MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Real MoulinUnaided.Whole.Real.BothHops
noncomputable section
namespace MoulinUnaided.Whole
open Classical Finset MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Real
open Moulin.Engine (Task)
open MoulinUnaided.Whole (Places)
open MoulinUnaided.Whole.Lines (lines Idle)
open MoulinUnaided.Whole.Parts.Sizes (Sized)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → Box.X Bool}

/-- The places of a set `X` that is not empty. -/
def places (X : Finset (Fin 127)) (h : X.Nonempty) : Places :=
  ⟨#X - 1, by have := card_le_univ X; simp only [Fintype.card_fin] at this; omega, X.image Fin.castSucc,
    by rw [card_image_of_injective _ (Fin.castSucc_injective _)]; have := card_pos.2 h; omega,
    fun x hx => by obtain ⟨y, -, rfl⟩ := mem_image.1 hx; exact y.2⟩
/-- How parties take their coins from `G`: any assignment of draws to keys, and of these keys to bytes of the random
source. -/
abbrev Coins (l : Places) (k : Kit G) (last : α → State G → Box.X Bool) := Draws.Hops (Real.game l k last) (mark l k last)
/-- The chance that the adversary `F` wins the whole game. -/
def wins (S : Coins l k last) (F : S.T.Machine) : ℝ := (S.T.m.hashed S.T.K S.T.read).chance F.shadow
/-- The price of reading draws from uniform cells, each within `δ` of its distribution. A draw with no reading stays fresh
at no price. No claim gives a reading for the assignment of `OwnCoins`, which has `2 n_b` keys and over `2^21` draws
a key. -/
def readings (S : Coins l k last) : ℝ := Fintype.card S.S.ι * S.S.K * S.S.δ + Fintype.card S.T.ι * S.T.K * S.T.δ
/-- The ideal signer's term for `Q` keys, where `Y` bounds the advantages of the solvers for each key. At `Q = 2^23` it is
`2^-110.9` for `Y = 0` and `2^-104.6` for `Y = 2^-128`. -/
def signer (Q : ℕ) (Y : ℝ) : ℝ :=
  Q * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
/-- The form of the bound. The adversary sends at most `2^76` messages, makes at most `2^180` quantum calls in
`2^32` layers and `2^180` classical calls, and gives outputs that meet `ok`. Each of the two assignments in `S` has
at most `2^100` keys. The first term is a figure at the caps and does not fall with smaller counts: `2^-64.3` for
one place and `2^-57.3` for 127. Let `n_b` be the cap on runs and `R` the cap `G.coins` on key sessions (`G.R` caps keys). `links` holds one CCA
term for each long-term key and each ciphertext between honest parties up to a cap for one key, used or not, two PRF
terms, `n_b / 2^256`, the rates of failure of the encapsulation scheme (a wrong key for each ciphertext, equal
ciphertexts for each pair under one key) and two searches for a collision of the hash, and `chains` holds a third
search. For each place, `named` holds `6 n_b` ring-LWE terms and at most `256 n_b (R + 2)` module-LWE terms with 38
samples, `8192 (R + 2)` with 6 samples, and `256 (R + 1)` for the commitments. `solved A x r` is the advantage of
the solvers for key number `r` at the place `x`. `idle` names runs that keep the numbering of runs in the proof. -/
def Bound (l : Places) (k : Kit G) (last : α → State G → Box.X Bool) (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G))
    (name : (ℕ → ℕ) → α → α) (ok : α → Prop) (e : ℝ) (solved : Player l k last → Fin 128 → ℕ → ℝ) : Prop :=
  ∀ (S : Coins l k last) (F : S.T.Machine) (Y : ℝ), S.Capped F → (∀ i, Leaves ok (F.shadow i)) → let A := S.behind F
    (∀ x ∈ lines l, ∀ r < G.R, solved A x r ≤ Y) →
    wins S F ≤ #(lines l) * (0.83 / 2 ^ 64) + 1.002 *
      (links A + chains A + ∑ x ∈ lines l, Real.named idle name A x + #(lines l) * (signer G.R Y + e) + readings S)
/-- **Unforgeability**, from MLWE and SelfTargetMSIS at the parameters of ML-DSA-65. The caps are `2^23` keys, `2^22`
resharings, `2^30` key sessions that a first honest party starts, `2^64` batches, attempts and runs, `2^64` long-term
keys and ciphertexts together, and 26 oracle calls for an algorithm of the encapsulation scheme. The ciphertexts count as the number of long-term keys times a
cap for one key, which is fixed before the game, and the game refuses a start that would pass this cap at the key of an honest receiver. The first form counts a
message that was not signed, and pays `2^-111` a place for two messages with one `μ`. The second counts a `μ` that was
not signed. -/
def Unforgeable : Prop := Real.Each fun G l k idle => Sized G k →
  Bound l k (Box.verdict Unsigned) idle onClaim (fun _ => True) (1 / 2 ^ 111)
    (fun A x r => learned idle onClaim A forged x r + targeted idle onClaim A forged x r) ∧
  Bound l k (Box.verdict Unmet) idle onClaim (fun _ => True) 0
    fun A x r => learned idle onClaim A forged x r + targeted idle onClaim A forged x r
/-- A signature has at most 55 hints. The standard verifier refuses all others. -/
def Stock : Claim → Prop | .forged _ _ σ => KeyOnly.weight σ.h ≤ 55 | .found .. => True
section
variable {New : State G → StoredShare → (m mu : Bytes) → Prop} (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G))
/-- The layers from the adversary past the ideal signer to the calls on key `r` with the matrix A given, at the place `x`, with the late seed `ω` given. -/
abbrev downAt (x : Fin 128) (r : ℕ) (ω : Omega) := (Real.ahead l k (Box.verdict New)).comp
  (programmedAt G.caps (above l k _ idle onClaim forged x r) (Real.Whole l k _) ω)
/-- The advantages of a key-only forger against ML-DSA-65 that sees all of `t` and of a finder of its key. The last term
pays for a message whose `μ` equals `H(pk)`. -/
def keyOnly (A : Player l k (Box.verdict New)) (x : Fin 128) (r : ℕ) : ℝ :=
  (1 + 1 / 2 ^ 180) * KeyOnly.nma (KeyOnly.forgerOn G.caps fun ω => (downAt idle x r ω).run A) +
    KeyOnly.recover (KeyOnly.finderOn G.caps ((Real.down l k _ idle onClaim forged x r).run A)) + 1 / 2 ^ 290
/-- Once the late seed is drawn, these solvers answer an oracle call by a routine with at most one call, from few stored values. They are
quantum programs around a quantum adversary, and in the usual model they pay three calls and three layers for each call. -/
def Light (x : Fin 128) (r : ℕ) (ω : Omega) {β : Type} (fin : Chain.Claim → Chain.State → β) : Prop :=
  let U := (Real.ahead l k (Box.verdict New)).comp ((programmedAt G.caps (above l k _ idle onClaim forged x r) (Real.Whole l k _) ω).comp
    (KeyOnly.solver G.caps fin))
  let w := 29561441658 + Parts.Sizes.Solvers.work k
  let data (t : U.σ) := ((Solvers.points t.2.1.1.1.2.2.1, (t.2.1.1.2.1, t.2.1.1.2.2.1), t.2.1.2), t.2.2.set)
  let fits d := CrsLayer.Sparse d.1.1 ∧ Chain.Written G.caps d.2
  Hop.Solver U (mark l k _) (fun _ => true) (fun A => (KeyOnly.solver G.caps fin).run ((downAt idle x r ω).run A)) data fits 1 w False ∧
  Unroll.Unrolls U (mark l k _) (fun _ => true) data fits 2 w
end
/-- **Unforgeability from key-only forgery and key recovery**, at the same caps and in the same two forms. Both problems
use the key distribution of FIPS 204 and show all of `t`, and the matrix is drawn apart from its seed. -/
def FromKeyOnly : Prop := Real.Each fun G l k idle => Sized G k →
  Bound l k (Box.verdict Unsigned) idle onClaim Stock (1 / 2 ^ 111) (keyOnly idle) ∧
  Bound l k (Box.verdict Unmet) idle onClaim Stock 0 (keyOnly idle)
/-- **Secrecy of shares.** The adversary wins with the whole share of `s` modulo `P`, or of `s₁` modulo `q`, that an
honest party stored. The claim says nothing on parts of a share or on the MAC key. The signer's term names MLWE alone. -/
def Secret : Prop := Real.Each fun G l k idle => Sized G k →
  Bound l k leaked idle onLeak (fun _ => True) 0 fun A x r => learned idle onLeak A Sim.leak x r
/-- **Consistency of keys.** On each committee, a key that an honest party reports is stored by all honest parties, and
stored shares of one key agree on `ρ` and `t`. On a committee with `T` honest parties or more, which needs `N ≥ 2T -
1` against `T - 1` corrupt parties, their shares also give one secret that is short, passes the key test and has the
image `t`. With fewer honest parties a solver cannot decide this, and it is not claimed. The bound pays 128 lines for
each place, coins come from a fixed function of their keys, and the solvers have no row in `Cheap`. -/
def Consistent : Prop := KeyPairs.Figure
/-- **Strong unforgeability, in a weak form.** An attempt is complete once all honest signers have begun their last step,
whether the test accepted it or not. The adversary wins by an accepted signature whose pair of `μ` and `w₁` belongs to
no complete attempt, or by two decoded signatures on one pair. The signer's term holds MSIS, and MLWE and
SelfTargetMSIS with the factor 3.82. The form on a named message has a number only in the ranges of `Ranged`, and
`2^180` quantum and `2^180` classical calls lie in none of them. The game is a copy of the whole game with a list of
attempts, and it has no row, witness or path. -/
def Strong : Prop := Listed.Figure
/-- The premises can be met with a toy encapsulation scheme at 2^23 signing keys, 2^24 long-term keys and 2^56 ciphertexts. At up
to these keys and ciphertexts, and at rates of failure of at most 2^-170, the bounds on forgery and on shares stay under twice
their first term for an adversary that does nothing. -/
def Witnesses : Prop := Roomy ∧ Met ∧ Real.Each fun G l k idle => Sized G k → Setting.Mild k →
  let T (_ : Fin 128) := signer G.R (1 / 2 ^ 290)
  let Meets {New} (A : Player l k (Box.verdict New)) (T' : Fin 128 → ℝ) :=
    (∀ i, Leaves Stock (A i)) ∧ (∀ x r, keyOnly idle A x r ≤ 1 / 2 ^ 290) ∧ T' = T
  Quits l k (Box.verdict Unsigned) idle onClaim (1 / 2 ^ 111) Meets T ∧ Quits l k (Box.verdict Unmet) idle onClaim 0 Meets T
/-- **The game can be played.** A run passes the final check of a key generation with corrupt parties. On an honest
committee whose first place is allowed, a run stores a key, and each two parties of a committee with `T = 2` sign each
message so that the signature verifies. The paths use chosen oracle values, among them one stream for all inputs of XOF, but hold for all values of H at the inputs of the PRF and of J of ML-KEM, and for each scheme whose honest keys pass its checks and whose ciphertexts decapsulate there. A toy scheme meets this premise, and ML-KEM has no instance here. They say
nothing on how often. No path passes a resharing or ends in a win. -/
def Plays : Prop := Path.Paths
/-- **The solvers' calls are counted.** The two layers that remove `G` from the coins forward each call or read a private
table. Behind them, each solver of the bounds on forgery and on shares answers an oracle call by a routine with at most two calls.
In the usual model this comes to three calls and layers for each call of the signer's and the channels' solvers, and to five for the engine's
and the commitments' solvers and the third search for a collision. For
a message the stated count is under `2^35` plus a small multiple of the calls that make all long-term keys and
ciphertexts, which comes to `2^72.3` at the cap of `2^64` on these. So the count charges these calls, which the first step alone makes, once for each message, and at `2^76` messages it is `2^147.3` for the signer's solvers and up to `2^148.3` for the others, also for an adversary with no oracle call. Priced at this count (203.8 bits in gates, `2^18` gates a call), the signer's term is `2^-15.3` at one place and `2^-8.4` at 127, and with the quantum sieve (191.8 bits) it passes 1 from 11 places. In gates it passes 1 from `2^162.7` classical calls of the adversary at one place and from `2^155.7` at 127. With these calls counted once, which no claim states, the count is `2^110.8` and the term `2^-51.8` to `2^-44.8`, still above the first term. Quantum solvers keep private random oracles and
read their stored values in superposition. The rows are stated for the two parts, and their composition is the general
rule for layers. They use the weaker form of `Hop.Solver`, which asks nothing of private oracles, and they do not count work: the
conditional draw in the engine's solvers passes at no call. -/
def Cheap : Prop := Draws.Passing ∧ Solvers.Shown ∧
  ∀ (G : Box.Setup) l (k : Kit G) New idle x r (β : Type) (fin : Chain.Claim → Chain.State → β), k.K.Costs k.c → k.K.Blank →
    Solvers.Signer l k (Box.verdict New) idle onClaim x r forged (KeyOnly.solver G.caps fin) (·.set) (fun _ => true) ∧
    ∀ ω, Light (l := l) (k := k) (New := New) idle x r ω fin
/-- One assignment is covered: the engine's draws and the dithers come under two keys, where the specification has three.
Seeds of encapsulations, openings of commitments, check bits and nonces stay fresh. In the game with coins from a fixed function
of their keys, counting two honest parties with different stored pairwise keys as a win adds nothing to the chance of a win. -/
def OwnCoins : Prop := Mark.All
/-- `Real.Host` lists the shapes of oracle calls. At each the game passes the call on once or refuses it, and it keeps its state. Its own table of
values is empty in all states that it reaches. The second clause says that each marked call has one of these shapes. -/
def Tables : Prop := Real.Host ∧ ∀ (G : Box.Setup) l (k : Kit G) (α : Type) (last : α → State G → Box.X Bool) (c : Real.Call l k last), mark l k last c →
  (∃ z, c = .inr z) ∨ (∃ z, c = .inl (.act (.ora (ora l k last z)))) ∨ (∃ p, c = .inl (.act (.ora (.free (.oracle p))))) ∨
    (∃ x, c = .inl (.act (.ora (.free (.move (.base (.inr x))))))) ∨ ∃ x, ¬ (net l k last).free x ∧ c = .inl (.act (.ora x))
/-- The number of places, and the first term at 127 places. The places 0 to `l` serve each committee with at most `l`
corrupt parties, and each kit with a committee has idle runs. -/
def Numbers : Prop := (∀ X h, #(lines (places X h)) = #X) ∧ (∀ l : Fin 127, #(lines (.upTo l)) = l + 1) ∧
  (∀ l : Places, (#(lines l) * (0.83 / 2 ^ 64) : ℝ) < 0.83 / 2 ^ 57) ∧ Lines.Serves ∧ Spare
end MoulinUnaided.Whole
