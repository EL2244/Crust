import MoulinMajority.Adaptive.Counted.Statement
import MoulinMajority.Adaptive.OnBytes.Statement
/-! # Majority Moulin on bytes under corruption during the game, with counted reductions

The four bounds on forgery and secrecy of MoulinMajority/Adaptive/OnBytes/Statement hold with reductions to ML-DSA-65 that are programs of the step machine
(Cost/Statement/Machine). The adversaries are classical, and they meet the game on bytes through the calls below. The limits of that file hold here too,
apart from the count of steps, and its sizes force M < 2^73. Follows states that the runs of the programs have the distribution of the reductions of that
file, up to ε for each step that the count allows. So each advantage gains 4 ε T. The term for ML-KEM stands as it is there. The file Kem in this folder
counts its solver, and the file Joined puts the two claims together. No program has a circuit, so nothing is claimed against calls in superposition.

Terms.
- A host is a machine. It runs one party for each of its places in committees, and w is the most places of one host. A fall is the adaptive corruption of
a host. The setup gives the parties, the committees and the caps on counts. The kit gives ML-KEM, the host of each party, the ordered pairs of hosts
between which a ciphertext may pass, and the cap r on ciphertexts for one pair.
- A query is a call of a random oracle, and a move is any other call of the adversary. M bounds the moves, B the bits of one move, and n the queries. G.n
is the number of parties. ε bounds the distance of the sampler from its Gaussians. The caps x hold M, B and ε.
- T is not the threshold here. It is the bound on a program's own steps and tolls that the numbers allow (spent). A toll is the price of a call that leaves
the program. The prices, in steps, are σ for a use of the setup or the kit, γ for a draw of the sampler, g for a Keccak permutation, κ for each bit of input to
the solver of linear inequalities, ζ for a signature of the stock signer, and η for each bit of input to ML-KEM.
- The prefix begins each message that a reduction signs or asks for. The oracle tie of the game gives the 21 rows of weights that tie the two sharings
of s₁. The named points are the 107 vectors that a party keeps after a commit point.

The claims take a table c of numbers and say something only at the numbers that are proved, which are in the file Numbers of this folder. A program may
depend on the setup, the kit, the sampler, the solver of linear inequalities, the caps, the prefix and the key number, within the length c 0. So the hard
problems must hold against programs with this much advice, which is under 2^37 bits. A program is chosen before the prices and the adversary. No run
depends on the prices (Unpriced in Witness/Spec of this folder), so T in the term 4 ε T may be read at prices 0. No premise bounds ε from above. Once ε T
reaches 1 at prices 0, each family meets Follows. At 2^23 keys the bounds are void long before, from about ε T = 2^-25.

The calls. Moves are those of the game on bytes. B bounds the whole code of a move and of the output. So it caps signed and forged messages, hedges and
the inputs of outside moves, and it does not bound queries. A share mod P takes 2^17 bits (computed), so a smaller B leaves some wins out. Among 128 parties, honest use needs 2^20.6 bits to name a committee. The longest reply has
2^21.2 bits in a key generation at threshold 128 (2^22.1 at threshold 3, and 2^20.7 for the first reply), 2^21.7 in a resharing, and 2^23.7 to 2^26.7
in a plain batch of 4 to 32 attempts. In a signing session it has up to 2^26.1 bits on 32 attempts, the most that a batch has (all computed). No figure is given for
packed batches, but no reply that a party answers has more than 2^33 bits (Taken). A longer reply is refused and still ends the run. A short reply that
fails the parse stands in for it, by hand.

A query of G or of the PRF names one of the 2^14 chunks of 2,048 bytes of its stream and gets this chunk, so n counts chunks in all terms. The game's one
call for all 21 rows of tie is left out, and G gives one row for each query. A fall shows the secrets of the host in full, and the first 2^22 values of each
share and of each named point. Each adversary of the game has a twin here with the same chance, no more moves and at most 2^14 times the queries (Twin). It
is brief if no move and no output of the adversary is long. This is read on all paths, also after replies that the game never gives. So a coordinator that hands a party's message on needs a guard that cuts at B, by hand, since the proved bound on such a message is 2^38 bits. By hand, one query for each chunk that it reads is enough. A program pays at least 16
permutations for a chunk, also where 64 bytes are read, and it absorbs the input anew for each chunk.

The own steps have a fixed part, a part for each party, a part for each move, a part for each move times w, and the prices of the solver of linear
inequalities and of the stock signer. The part for each move pays ahead for the work at later falls. The programs of the proof store their tables by key,
by session and by host. They compute a whole stream once, in the step that fixes its draws, and keep it. They draw the streams for given dithers and
given wide masks by exact samplers. No definition asks this, but the count rests on it.

Premises that the four bounds of MoulinMajority/Adaptive/OnBytes/Statement lack. The bound B holds. The prefix has at most 257 bytes, all counts lie under 2^256, and
ε is at least 2^-1000. The cap r lies under 2^256, a host has at most 2^16 places, and keys of ML-KEM have at most 4,096 bytes. The hard problems have the
forms of MoulinMajority/Adaptive/Counted/Statement, and proofs/counted-reductions.md lists the general premises of the cost model.

What the count leaves free. This list takes the place of the list in MoulinMajority/Adaptive/Counted/Statement, whose items on circuits, upkeep and room do not apply.
- The adversary's own run, and the bits of replies that it reads. Replies go to it by pointer. The machine's rule reads the adversary's time at its worst case
over replies of the stated length, which is 2^140.3 bits for a fall at 2^64 moves. This rule is not followed here. The adversary is stopped after its true
running time, by an argument by hand. A read in a table costs twice the bits of its key, up to 46 steps for a value of a vector. No number pays for the
adversary's walks over the host keys and over the lists that a fall shows.
- The texts of the setup, the kit, ML-KEM, the sampler and the solver of linear inequalities, so the claims say something only where these are short. Their
prices are read at their true values on all inputs. A use of the setup or the kit lists the members of a committee or the places of a host. This takes a pass
over all parties unless the texts invert their maps. The solver of linear inequalities is not linear, so κ is read at its longest input, and ζ grows with
the bound L on the passes of the stock signer. No number bounds η, κ or ζ.
- A uniform number below a bound that is no power of two is drawn exactly. No claim shows a sampler with a small ε at the example price.
- The answers to queries, which have a stated price each. A program pays two permutations for each block of a query. An adversary that keeps the state of a
sponge between queries may pay far less, and no ratio is claimed.
- Memory. All tables stay to the end. A stream that is kept has 2^28 bits, and a run may keep up to about 2^43 bits of them (by hand). The tables of the exact samplers are made once, and the
fixed part of at most 2^98.1 steps pays for them.
- The hash, G, the PRF and ExpandA off the seed of the instance are private random oracles of the programs, at g for each block. A program keeps their inputs
and answers. -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted
open Classical Finset Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open MoulinMajority.Counted (Prices Caps lent)
open MoulinMajority.Adaptive.Counted (Instance Signed Family Within vec outputs)
open scoped ENNReal MoulinMajority.Adaptive.Counted
variable {G : Setup} {α : Type}

/-- The answers of H. -/
abbrev Hash := Adaptive.Counted.Hash
abbrev Chunk := Fin 2048 → Fin 256
/-- Chunk number i of a stream. -/
def chunk (i : ℕ) (s : Stream) : Chunk := fun j => Moulin.Engine.nth s (2048 * i + j)
/-- The adversary's calls: queries of H, ExpandA, the hash, G and the PRF, the moves of the game on bytes, and the fall of a host. -/
inductive Call (G : Setup)
  | h (y : Bytes) | a (rho : Shared.Gauss.Key) | hash (y : Bytes) | g (w y : Bytes) (i : Fin (2 ^ 14)) | prf (key w y : Bytes) (i : Fin (2 ^ 14))
  | committee (ρ : ℕ) (data : Bytes) | outside (h : Party G) (ct : Bytes) (y : Bytes ⊕ List Bytes) (i j low high : Bytes)
  | start (j : Party G) (task : Bytes) | reply (c : ℕ) (common private' : Bytes) | abort (c : ℕ) | sign (c : ℕ) (opening : Bytes)
  | hedge (y : Bytes) (n : ℕ) | refused (c : ℕ) (o : Party G) | fall (h : Party G)
abbrev Call.Reply : Call G → Type | h _ => Out | a _ => Mat | hash _ => Dig | g .. | prf .. => Chunk | fall _ => Val | _ => Option Bytes
/-- Queries are of the kinds 0 to 4, and moves of kind 5. -/
def Call.kind : Call G → ℕ | h _ => 0 | a _ => 1 | hash _ => 2 | g .. => 3 | prf .. => 4 | _ => 5
def Call.isOra (z : Call G) : Bool := z.kind < 5
instance : Data (Call G) := ⟨fun
  | .committee ρ d => code (2, ρ, d) | .outside h ct y i j u v => code (3, h, ct, y, i, j, u, v) | .start j d => code (4, j, d)
  | .reply c u v => code (5, c, u, v) | .abort c => code (6, c) | .sign c d => code (7, c, d) | .hedge y n => code (8, y, n)
  | .h y => code (9, y) | .a rho => code (10, rho) | .hash y => code (11, y) | .g w y i => code (12, w, y, i)
  | .prf key w y i => code (13, key, w, y, i) | .refused c o => code (14, c, o) | .fall h => code (15, h)⟩
instance : ∀ z : Call G, Data z.Reply := fun z => by cases z <;> infer_instance
instance : ∀ z : Call G, Nonempty z.Reply := fun z => by cases z <;> first | infer_instance | exact ⟨num 0⟩
/-- The points after each commit point and the stored shares of one place. -/
def points (online : List (ℕ × OutputShares)) (stored : List (KeyInfo × Vals)) : Val :=
  code (online.map fun x => (x.1, outputs.map fun o => vec (x.2 o)), stored.map fun x => (x.1, vec x.2))
/-- What a fall shows. -/
def exposed (y : Exposed G) : Val := code ((y.1.seed, y.1.coins, y.1.pairs, y.1.names), y.2.map fun x => (x.1, points x.2.1 x.2.2))
/-- Each call becomes one call of the game on bytes. -/
def Call.read : (z : Call G) → Prog (ByteMove G) ByteMove.Reply z.Reply
  | h y => call (ByteMove.ora (.h y)) | a rho => call (ByteMove.ora (.a rho)) | hash y => call (ByteMove.fn (.hash y))
  | g w y i => chunk i <$> call (ByteMove.fn (.g w y)) | prf key w y i => chunk i <$> call (ByteMove.fn (.prf key w y))
  | committee ρ d => call (ByteMove.committee ρ d) | outside s ct y i j u v => call (ByteMove.outside s ct y i j u v)
  | start j d => call (ByteMove.start j d) | reply c u v => call (ByteMove.reply c u v) | abort c => call (ByteMove.abort c)
  | sign c d => call (ByteMove.sign c d) | hedge y n => call (ByteMove.hedge y n) | refused c o => call (ByteMove.refused c o)
  | fall s => (fun y => code (y.map exposed)) <$> call (ByteMove.fall s)
abbrev Adversary (G : Setup) (α : Type) := (Party G → Bytes) → Prog (Call G) Call.Reply α
/-- The adversary of the game on bytes that these calls make. -/
def onWire (A : Adversary G α) : ByteAdversary G α := fun pk => (A pk).via Call.read

variable (k : Kit G)
/-- The library of MoulinMajority/Adaptive/Counted/Statement, with the host of a party, the places of a host, the test on a pair of hosts and the cap r at σ
steps beside one for each bit of the input, and ML-KEM at η steps for each bit of its input. -/
def library (D : Val → PMF ℤ) (S : LowBits.Solver) (y : Prices) (η : ℕ) : Library := let E := Adaptive.Counted.library G D S y
  { E with
    box := fun
      | 10 => lent k.host | 11 => lent fun h => (k.places h).sort (· ≤ ·) | 12 => lent fun p : Party G × Party G => p ∈ k.pairs
      | 13 => lent fun _ : Unit => k.r | 14 => lent k.K.gen | 15 => lent fun x : _ × _ => k.K.enc x.1 x.2
      | 16 => lent fun x : _ × _ => k.K.dec x.1 x.2 | 17 => lent k.K.key | 18 => lent k.K.ct | i => E.box i
    fee := fun i v => if i < 10 then E.fee i v else if i < 14 then y.σ + v.size else η * v.size }
/-- The most places of one host. -/
def width : ℕ := univ.sup fun h => #(k.places h)

variable (x : Caps) (y : Prices) (η : ℕ) (E : Library)
/-- At most M moves, each of at most B bits, and an output of at most B bits. -/
def Brief [Data α] (A : Adversary G α) : Prop := Sends Call.isOra A x.M ∧ ∀ i,
  Law.Calls (fun z => !z.isOra ∧ x.B < (code z).size) (A i) 0 ∧ Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ x.B
section
variable (c : ℕ → ℕ)
/-- The bill of MoulinMajority/Adaptive/Counted/Statement from entry i of the table on, and bits of input to ML-KEM. -/
def bill (i : ℕ) : ℕ := Adaptive.Counted.bill x y c i + c (i + 4) * η
/-- The own steps and tolls: once, for each party, for each move, for each move and place of a host, and for the solver of linear
inequalities and the stock signer. -/
def spent : ℕ := bill x y η c 8 + G.n * bill x y η c 16 + (x.M + 1) * (bill x y η c 24 + width k * bill x y η c 40) + c 32 * y.κ + c 33 * y.ζ
variable (A : Adversary G Win) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
  [∀ z, Data (R' z)] [Data α'] [Nonempty α']
/-- The program that the reduction M makes of the adversary A. -/
def runs : I' → Prog Q' R' α' := (M.layer E Call.isOra).run A
/-- The reduction has length at most c 0. On inputs of at most 2^20 bits and replies from below of at most ρ bits, it takes at most the own steps spent.
The host keys and its replies have at most (c 1 + c 2 B) (M + 1) bits and c 3 more for each party, and a reply to a move other than a fall has at most
c 7. It answers each query in the stated steps. -/
def Timed (ρ : ℕ) : Prop := M.size ≤ c 0 ∧
  M.Costs I' α' R' E Call.isOra ρ ((c 1 + c 2 * x.B) * (x.M + 1) + c 3 * G.n) A (2 ^ 20) (spent k x y η c) fun s =>
    M.Quick (Call.Reply (G := G)) R' E Call.isOra ρ (2 ^ 18) (fun z => MoulinMajority.Counted.Forgery.steps y c z.kind (code z).size) s ∧
    ∀ z : Call G, ¬ z.isOra → ¬ z matches .fall _ → (code z).size ≤ x.B →
      Cost.Ends R' E ρ (fun r _ => r.1.fst.size ≤ c 7) (run E M.host (pair (code z) s)) 0
end

variable (c : ℕ → ℕ → ℕ) (F : Family) (A : Adversary G Win)
/-- The numbers c 0 serve the forgers, c 1 the signer, c 2 the forger against the stock signer, and c 3 the solvers of MLWE and SelfTargetMSIS. -/
def Costed : Prop := ∀ κ < G.maxKeys, (∀ all, Timed k x y η E (c 0) A (F.forger all κ) Instance Hash (Bytes × Sig) (2 ^ 14)) ∧
  Timed k x y η E (c 1) A (F.signer κ) Instance Hash (Bytes × Sig) (2 ^ 14) ∧
  Timed k x y η E (c 2) A (F.stock κ) Instance Signed (Bytes × Sig) (2 ^ 16) ∧
  Timed k x y η E (c 3) A (F.mlwe κ) Instance Hash Prop (2 ^ 14) ∧ Timed k x y η E (c 3) A (F.sis κ) Instance Hash World.Target (2 ^ 14)
/-- The programs follow the reductions of MoulinMajority/Adaptive/OnBytes/Statement. -/
def Follows (pre : Bytes) (S : LowBits.Solver) : Prop := ∀ κ < G.maxKeys, ∀ i : Instance, let B := reduced (k := k) (onWire A)
  let e (j : ℕ) : ℝ≥0∞ := x.ε * spent k x y η (c j)
  (∀ all, Within (R' := Hash) (2 ^ 14) (e 0) (forgerFalls G all κ B i) (runs E A (F.forger all κ) _ Hash _ i)) ∧
  Within (R' := Hash) (2 ^ 14) (e 1) (signerFalls G κ B pre i) (runs E A (F.signer κ) _ Hash _ i) ∧
  Within (R' := Signed) (2 ^ 16) (e 2) (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerFalls G false κ B)) i) (runs E A (F.stock κ) _ Signed _ i) ∧
  Within (R' := Hash) (2 ^ 14) (e 3) (Ladder.toMlwe .rom true 55 (forgerFalls G false κ B) i.1 i.2) (runs E A (F.mlwe κ) _ Hash _ i) ∧
  Within (R' := Hash) (2 ^ 14) (e 3) (Ladder.toStmsis .rom true (forgerFalls G false κ B) i.1 i.2) (runs E A (F.sis κ) _ Hash _ i)
/-- The four bounds, for an adversary with n queries. -/
def Bounds : Prop := Sized G (moves k x.M) → ∀ n ≤ 2 ^ 256, (∀ i, Law.Calls Call.isOra (A i) n) →
  let m := moves k x.M; let n' := 2 * n + 8 * (x.M + 2); let q : ℝ := 2 * n + calls x.M; let e := fixedPoint n' m
  let win (all) := (onBytes k (stock all false)).chance (onWire A)
  let rest (all) := collision n' m + hashTerms k q (calls x.M) + kemTerm k (stock all false) (onWire A) q
  let slack (j : ℕ) : ℝ := 4 * x.ε * spent k x y η (c j)
  let forging (all κ) := World.rom.nma65 true (runs E A (F.forger all κ) Instance Hash (Bytes × Sig)) + slack 0
  win false ≤ lossFalls G (fun κ => forging false κ + e) + rest false ∧
  win true ≤ lossFalls G (fun κ => forging true κ +
    (World.rom.nma65 true (runs E A (F.signer κ) Instance Hash (Bytes × Sig)) + slack 1 + 1 / 2 ^ 171) + e) + rest true ∧
  (∀ L, 814 ≤ L → L ≤ 2 ^ 64 → win false ≤ lossFalls G (fun κ =>
    World.rom.euf65 false L (runs E A (F.stock κ) Instance Signed (Bytes × Sig)) + slack 2 + 1 / 2 ^ 199 + e) + rest false) ∧
  win false ≤ lossFalls G (fun κ => World.rom.mlwe65 (fun a t => runs E A (F.mlwe κ) _ Hash _ (a, t)) +
    World.rom.stmsis65 (fun a t => runs E A (F.sis κ) _ Hash _ (a, t)) + 2 * slack 3 + e) + rest false
/-- The hypotheses of MoulinMajority/Adaptive/Counted/Statement, a fit kit, a cap r under 2^256, at most 2^16 places at a host, and keys of ML-KEM of at most
4,096 bytes. -/
def Given (D : Val → PMF ℤ) (pre : Bytes) : Prop := Adaptive.Counted.Given G D x pre ∧ k.Ok ∧ k.r < 2 ^ 256 ∧ width k ≤ 2 ^ 16 ∧
  ∀ s, (k.K.gen s).1.length ≤ 4096 ∧ (k.K.gen s).2.length ≤ 4096
/-- One family of programs serves all prices and adversaries. -/
def Claims : Prop := ∀ G (k : Kit G) D x pre S, Given k x D pre → ∃ F : Family, ∀ y η (A : Adversary G Win), let E := library k D S y η
  Brief x A → Costed k x y η E c F A ∧ Follows k x y η E c F A pre S ∧ Bounds k x y η E c F A
end MoulinMajority.Adaptive.OnBytes.Counted
