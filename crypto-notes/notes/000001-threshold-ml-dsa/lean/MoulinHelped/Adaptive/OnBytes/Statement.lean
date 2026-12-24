import MoulinHelped.Adaptive.OnBytes.Model.Reduction
import MoulinHelped.Adaptive.Further
/-! # Helped Moulin on bytes under corruption during the game: the claims

The game is in `Model/Game` and `Model/Wire`, and the two reductions in `Model/Reduction`. All hosts start honest, and the adversary lets them fall at
times of its choice. A fall shows the seed of the host's ML-KEM key, the bytes of each call of its randomness source, its pair keys, run keys and
seeds, its points after each commit point, with its points of the MAC keys and masks and its share of the deposit, and its stored shares with their
tags. The bytes that its samplers read are values of G on these seeds, and its pads and padded messages follow from its pair keys. Theorem 4 of
proofs/adaptive-moulin-majority.md carries Theorems 1 and 2 to helped Moulin. The claims are its part of Theorem 2 on forgery and secrecy, for classical calls
and online phases of four or six rounds as the adversary picks, plain and packed, within the limits below. In one point they go further, since
encapsulations take their coins from the source through G.

A win on bytes costs the same win over ideal channels (`Adaptive/Statement`) and two terms. The term for ML-KEM is a sum over the ordered pairs of a
sending host and a key. Each pair costs an advantage in IND-CCA2 with one key and r challenges, and 4 c / 2^256, where c = 2 n + 2^40 (M + 2)
counts the calls of the adversary and of honest code. `Single` bounds such an advantage by r advantages in a game with one challenge, so that game is
charged once for each place of a ciphertext. Both games have two phases: they decapsulate a ciphertext until it is given as a challenge, and the proof
uses this. `StandardKem` leads on to the usual game, at the count of decapsulations times the spread of ciphertexts for each place, under a heuristic
premise that the claims here do not have (2^-122 in all at 2^39 places, 2^64 moves and a spread of 2^-255, by hand). No claim joins the two. The other term pays
for guessed tags, for guessed or equal values of 64 bytes, for spent streams, and for failed or repeated ciphertexts over all places. No set of
parties is guessed in the terms for ML-DSA. The bound over ideal channels pays 2^-168 for the MACs for each party's part in a run, charged on the
cap on these parts and not on M. It passes the 2^-133 of one key from a cap of 2^35 and the 2^-110 of 2^23 keys from 2^58. A cap that does not bite is M,
which gives 2^-104 at 2^64 moves and 2^-96 at 2^72, and from 2^168 the bound is void, which no premise bars. The rows below leave this term out: with it the first
row is 2^-104.0 at a cap of 2^64, and the others do not move. Pads after the commit point, the pad of the deposit and the pads of four rounds share one label
and one pair key, and the term for equal values of 64 bytes pays for contexts that meet.

Sizes by hand, with 2^-174.8 for a failure of ML-KEM-1024, 2^-256 for two equal ciphertexts, and c / 2^256 for the advantage at each place of a
ciphertext (the search on its 32 bytes). With all advantages at 0 the term for ML-KEM is still 2^-111 at 2^14 pairs and 2^128 calls, above the
2^-133 of one key and just under the 2^-110 of 2^23 keys, and it passes 1 from 2^239 calls, which the premises allow. The rows leave out the terms for ML-DSA. At 2^128 calls a search among challenges wins the game with a chance near 2^-98.3, which costs at least 2^-98.1 for one key, above the first row, and 2^-75.1 if it is read at each of 2^23 keys, above the second (code/calc/terms/search_floors.py).
- One key generation among 128 hosts (2^14 pairs, r = 1), 2^128 calls: 2^-160.8 and 2^-228 for ciphertexts, and 2^-110.7 for ML-KEM.
- 2^16 pairs and r = 2^23: 2^-135.8 and 2^-178, and 2^-88 at 2^128 calls or 2^-36 at 2^180.
- 2^14 pairs and r = 2 M, where the cap below should not bite (no claim states this): 2^-95.8, 2^-98 and 2^-48 at 2^128 calls and 2^64 moves, and void at 2^180 and 2^70.

The search on ciphertexts leaves out the lattice problem of ML-KEM-1024, and this problem leads (security/margins.md, Table 2). Take one advantage for each place. At the estimate of 262.3 bits in gates, with a call as 2^18 gates,
the figures 2^-110.7, 2^-88, 2^-36 and 2^-48 become 2^-101.3, 2^-76.3, 2^-24.3 and 2^-36.3. At the core-SVP estimate of 252.6 bits they become 2^-109.1, 2^-84.6, 2^-32.6 and 2^-44.6 with a call as
one unit, and 2^-91.6, 2^-66.6, 2^-14.6 and 2^-26.6 with a call as 2^18 units (by hand). By the same rule in gates, ML-DSA-65 gives about 2^-57 for one key and 2^-34 for 2^23 keys at 2^128 calls (`MoulinMajority/AnyDepth/Terms`).

What the game enforces or refuses.
- In a resharing a party ends its run at the first reply unless, for each standing peer that sends it a ciphertext, the reply lists the nonce of a run of this peer on
  the same task and hands on the ciphertext of that run. This covers pairs of two new parties too, and no pair of two old ones. A real party goes on to the echo. So the claims
  cover only resharings whose first round is authentic between standing parties, and the case of unequal keys with a later fall, which proofs/adaptive-moulin-majority.md covers, is left out.
  In a resharing from T parties at f = T - 1 this binds the one old party that stands.
- The refusals of the static wire hold, with a copy of a standing host's key at a fallen place among them. A receiver starts only on a key that
  a party stored while it stood.
- The game keeps the ordered pairs of hosts and the cap r by refusing Encaps, and no party keeps these counts. The adversary starts key runs at will, so
  the small sizes above rest on this refusal. At a real party approvals bound r, and they are left out. With no pairs the term is 0 and no key is made.
  Committees, their shapes and their hosts are fixed ahead, and standing hosts serve other committees through one move alone.
- Each host has one seed for its ML-KEM key for life. It is uniform, where the specification derives it through the PRF from fresh bytes. A fall stops
  at the 64 bytes of each call of the source. The specification passes raw bytes through the PRF under a long-term secret first, so a real fall shows one
  more layer, which is left out. The hedge of the game is another thing, a public input of G that the adversary names.
- A fall is refused if any committee of the host would pass its bound f, where proofs/adaptive-moulin-majority.md gives up only the keys of that committee.
- The game refuses a start at the cap on parts in runs, a count over all parties that no party keeps. The other caps void a win, and a win counts under a share whose holder never fell. The sizes force M < 2^73, which is at most 2^61.7 whole batches among 128
  parties. A forgery is a decoded signature under Verify_internal. The step to ideal channels holds for
  verdicts that read only what `Outward` lists.

Where the model departs from the code. The steps of a batch still read the pad on the session identifier, and the wire turns it into the pad on the
context of the deposit, so a fall shows a share of the deposit under the first pad, which the code does not hold. Nothing is erased, so a fall shows
more than the code holds, the term of a helper among it. A signer whose verdict fails reads its pads and drops them, where the specification reads none. A
failed phase leaves its batch usable, and no rule ties the kind of a phase to earlier failures.

Work is not counted, and the sizes above stand only for reductions that index their tables and draw streams lazily. No claim writes that form. As
written, the relay scans its lists of shown names and stated values at each call. At 2^64 moves they hold up to about 2^70.6 and 2^76.8 entries from batches,
and 2^71 and 2^77.5 from resharings where r allows them, so 2^128
calls cost up to about 2^199 and 2^205.5 steps against the 2^181 of ML-DSA-65, and pass it from about 2^40 moves. A call of the PRF also indexes two lists inside its
scan of the shown encapsulations, which passes that price from about 2^20 moves once the number of pairs times r reaches about 2^27 (r = 2^13 among 128 hosts)
and costs 2^205 at 2^39 places. At a cap of 2^23 keys the sum over the keys is void from the work 2^157.9 on (half of it for two advantages), which these scans
pass from about 2^17 moves, or from about 2^8 moves once the number of pairs times r reaches about 2^15. With indexed tables the
work at 2^128 calls is about 2^153 bytes. At 2^180 calls the terms for ML-DSA say nothing in any form, since the forger's calls alone are 2^181.
The simulator of `Adaptive/Statement` runs below the relay, with draws for all pairs of parties of the game and no light form. It draws 2 + 128 n tables for each session,
where n counts the places of all committees, and on bytes a session costs two moves. At 2^64 moves this is 2^117 pairs of values at n = 128 and over 2^186 with 2^23 committees, inside the
sizes here, so the figure for indexed tables needs lazy draws too. The other figures of this paragraph are those of majority Moulin, and the pads of four
rounds add at most 2^8 entries a move. `Adaptive/Statement` gives the simulator's work at
2^64 batches among 128 parties, which lies outside the sizes here. It also prices 2^64 phases of four rounds among 128 signers (2^154.6 stored, over 2^181 as
written), and 2^63.8 such phases lie inside. The solver against ML-KEM runs the
parties' code, scans the shown encapsulations at each call of the PRF and logs the call. Priced at this work, with an estimated 2^17 steps for an Encaps, the 2^-88 above becomes 2^-68, or 2^-30
with lists read as written. At the core-SVP estimate of 252.6 bits, with a step as one unit as for ML-DSA-65, these two are 2^-47.6 and 2^-9.6. Its calls are counted here and in `Solvers`, by a loose cap: 2^94 at 2^64 moves, above the 2^64 chosen ciphertexts
of the usual model, where a move makes at most 255 calls by reading. The relay draws streams that give a stated dither or stated wide masks, for which
rejection is not feasible. `MoulinMajority/Counted` has an exact sampler for the first (2^96.4 steps once and about 2^35 a draw), and the proof of `MoulinMajority/Adaptive/OnBytes/Counted` has one
for the second in majority Moulin (on the same tables, at most 2^35 steps a draw). No claim ties them to this relay. `Quantum/Circuits` has a relay of the same distribution on uniform private oracles, and counts the calls of the forger and
the finder around it. All figures of this paragraph are by hand.

The wire is a changed copy of the static one, with no tie to code. `Witness` runs a key generation on it, and shows that the first reply of a resharing
passes the new test on unchanged ciphertexts. No batch, deposit, signing session or whole resharing is run on it.

Left out: calls in superposition (see `Quantum`), oracles that cannot be programmed, the sealed layer, sources that repeat or are weak, copied processes, approvals,
disks and certificates, committees named during the game, a mobile adversary, key consistency, identification, key files, strong unforgeability,
and the limits that `Adaptive/Statement`, `Adaptive/Model/Game` and `Model/Bytes/Game` of this family list. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
open Common (Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

/-- The setup is fit, parties have the points 1 to N, each host is its own host, and ciphertexts have 1,568 bytes. Nothing asks that honest keys
or ciphertexts pass the KEM's own tests. -/
def Kit.Ok (k : Kit G) : Prop := G.Fit ∧ (∀ j, G.point j ≤ #(G.members (G.committee j))) ∧ (∀ j, k.host (k.host j) = k.host j) ∧
  ∀ y m, (k.K.enc y m).1.length = 1568
/-- The verdict reads the falls, the parties and transcripts of the runs, the state after the commit point and the openings of signing sessions. -/
def Outward (last : α → Stand G → X Bool) : Prop := ∀ a z z', z.falls = z'.falls → z.s = z'.s → z.opened = z'.opened →
  z.w.runs.map (fun b => (b.party, b.transcript)) = z'.w.runs.map (fun b => (b.party, b.transcript)) → last a z = last a z'
/-- The advantage of the solver for the pair p of hosts, in IND-CCA2 with one key and r challenges. -/
def advantageAt (k : Kit G) (last : α → Stand G → X Bool) (A : ByteAdversary G α) (p : Party G × Party G) : ℝ :=
  ManyKeys.cca k.K Unit k.r ((toKem k p).run ((safe k false).run ((above k last).run A)))
/-- Failed and repeated ciphertexts, over all places of a ciphertext. -/
def placeTerms (k : Kit G) : ℝ := let m : ℝ := #k.pairs * k.r; m * k.K.fail + m ^ 2 * k.K.clash
/-- The term for ML-KEM at c calls: for each ordered pair of hosts, the advantage and a guess of 32 bytes. -/
def kemTerm (k : Kit G) (last : α → Stand G → X Bool) (A : ByteAdversary G α) (c : ℝ) : ℝ := ∑ p ∈ k.pairs, (advantageAt k last A p + 4 * c / 2 ^ 256)
/-- Guessed tags, guessed or equal values of 64 bytes, spent streams, and failed or repeated ciphertexts, at c calls of which m are those of honest code. -/
def hashTerms (k : Kit G) (c m : ℝ) : ℝ := m / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 + placeTerms k
/-- A classical adversary with n calls of the oracles and M other moves, falls among them. -/
def Counted (A : ByteAdversary G α) (n M : ℕ) : Prop := (∀ i, Law.Calls ByteMove.isOra (A i) n) ∧ Sends ByteMove.isOra A M

/-- Each win on bytes costs the same win over ideal channels, the term for ML-KEM and the terms for the hashes. -/
def ChannelsIdeal : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A n M, k.Ok → Outward last → Counted A n M →
  let c : ℝ := 2 * n + calls M
  (onBytes k last).chance A ≤ (gameFalls last).chance (reduced (k := k) A) + hashTerms k c (calls M) + kemTerm k last A c
/-- The moves and falls over ideal channels for M moves on bytes. A host falls with all its places. -/
def moves (k : Kit G) (M : ℕ) : ℕ := (2 ^ 17 + univ.sup fun h => #(k.places h)) * (M + 2)
/-- The reduced adversary makes at most 2 n + 8 (M + 2) calls of the oracles. -/
def ReducedCounts : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (A : ByteAdversary G α) n M, k.Ok → Counted A n M →
  (∀ i, Law.Calls Act.isOra (reduced (k := k) A i) (2 * n + 8 * (M + 2))) ∧ Sends Act.isOra (reduced (k := k) A) (moves k M)
/-- The sizes of `Adaptive/Statement`, read at the moves of the reduced adversary. -/
def Fits (k : Kit G) (A : ByteAdversary G Win) (n M : ℕ) : Prop := k.Ok ∧ Sized G (moves k M) ∧ n ≤ 2 ^ 256 ∧ Counted A n M
/-- A forgery on bytes costs a key-only forgery of stock ML-DSA-65 with t shown, and the terms for ML-KEM and the hashes. -/
def Unforgeable : Prop := ∀ G (k : Kit G) A n M, Fits k A n M → let n' := 2 * n + 8 * (M + 2); let c : ℝ := 2 * n + calls M
  (onBytes k (stock false false)).chance A ≤
    lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G false κ (reduced (k := k) A)) + fixedPoint n' (moves k M)) + collision n' (moves k M) +
    hashTerms k c (calls M) + kemTerm k (stock false false) A c
/-- A forgery, a secret for a stored key or the share of a party that never fell costs two key-only forgeries, and the same terms. -/
def Secret : Prop := ∀ G (k : Kit G) A n M pre, Fits k A n M → let n' := 2 * n + 8 * (M + 2); let c : ℝ := 2 * n + calls M; let B := reduced (k := k) A
  (onBytes k (stock true false)).chance A ≤ lossFalls G (fun κ => World.rom.nma65 true (forgerFalls G true κ B) +
      (World.rom.nma65 true (signerFalls G κ B pre) + 1 / 2 ^ 171) + fixedPoint n' (moves k M)) + collision n' (moves k M) +
    hashTerms k c (calls M) + kemTerm k (stock true false) A c
/-- The first bound from EUF-CMA of the stock signer, as in `Adaptive/Further`. -/
def UnforgeableFromStock : Prop := ∀ G (k : Kit G) A n M, Fits k A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  let n' := 2 * n + 8 * (M + 2); let c : ℝ := 2 * n + calls M
  (onBytes k (stock false false)).chance A ≤ lossFalls G (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38)
      (LowBits.silent .rom (forgerFalls G false κ (reduced (k := k) A)))) + 1 / 2 ^ 199 + fixedPoint n' (moves k M)) + collision n' (moves k M) +
    hashTerms k c (calls M) + kemTerm k (stock false false) A c
/-- The first bound from ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def UnforgeableFromLattices : Prop := ∀ G (k : Kit G) A n M, Fits k A n M →
  let n' := 2 * n + 8 * (M + 2); let c : ℝ := 2 * n + calls M; let F (κ) := forgerFalls G false κ (reduced (k := k) A)
  (onBytes k (stock false false)).chance A ≤ lossFalls G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (F κ)) +
      World.rom.stmsis65 (Ladder.toStmsis .rom true (F κ)) + fixedPoint n' (moves k M)) + collision n' (moves k M) +
    hashTerms k c (calls M) + kemTerm k (stock false false) A c
/-- The verdicts of the claims read no more than the step to ideal channels keeps. -/
def VerdictsOutward : Prop := ∀ (G : Setup) all onMu, Outward (stock (G := G) all onMu) ∧ Outward (Stand.wins (G := G) onMu)
/-- The solver against ML-KEM makes at most 2^30 (M + 2) calls of Encaps and Decaps, whatever the adversary asks of the oracles. -/
def KemSolverCalls : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) (A : ByteAdversary G α) n M p y, k.Ok → Counted A n M →
  Law.Calls (fun _ => true) ((toKem k p).run ((safe k false).run ((above k last).run A)) y) (2 ^ 30 * (M + 2))
/-- The terms for the hashes beside those for ciphertexts, and the guess for one pair of hosts, at 2^128 calls and 2^64 moves, and at 2^180 calls and
2^70 moves, with the guess summed over 2^14 pairs at the first setting. -/
def Figure : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ), let c : ℝ := 2 * n + calls M
  (n ≤ 2 ^ 128 → M ≤ 2 ^ 64 → hashTerms k c (calls M) ≤ 1 / 2 ^ 151 + placeTerms k ∧ 4 * c / 2 ^ 256 ≤ 1 / 2 ^ 124 ∧
    (#k.pairs ≤ 2 ^ 14 → ∑ _p ∈ k.pairs, 4 * c / 2 ^ 256 ≤ 1 / 2 ^ 110)) ∧
  (n ≤ 2 ^ 180 → M ≤ 2 ^ 70 → hashTerms k c (calls M) ≤ 1 / 2 ^ 145 + placeTerms k ∧ 4 * c / 2 ^ 256 ≤ 1 / 2 ^ 72)
end MoulinHelped.Adaptive.OnBytes
