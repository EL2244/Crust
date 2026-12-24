import MoulinHelped.Adaptive.Counted.Calls
import MoulinHelped.Adaptive.Further
/-! # Helped Moulin under corruption during the game, with counted reductions

The six bounds of Adaptive/Statement and Adaptive/Further hold with reductions that are programs of the step machine (Cost/Statement/Machine
and Circuit), against adversaries that meet the game through the codes of Adaptive/Counted/Calls. The cost model is that of
MoulinHelped/Counted, and proofs/counted-reductions.md lists its general premises. Follows states that the runs of the programs have the
distribution of the reductions of Adaptive/Statement and Adaptive/Further, up to ε for each step that the count allows. This pays for the
sampler and for coins of real bias that are cut to finite precision. The programs of the proof store their tables by session, by party and
by committee, and draw for the parties of a session alone. At a fall they patch the sessions of one committee and the rounds of four in
which the party signs. No definition asks this, but the count rests on it.

Terms. A fall is an adaptive corruption, and a patch is the simulator's rewriting of a session or of a round of four at a fall
(Adaptive/Model/Simulator). A run is the part of one party in a key generation, batch or resharing, and the setup has a cap on runs
(maxRuns). In this file T is not the threshold. It is the bound on a program's own steps and tolls that the numbers allow (spent). A toll is
the price of a call that leaves the program. The room bounds the bits in the copies of tables that queries read in superposition.

The claims take a table c of numbers and say something only at the numbers that are proved, which are in Adaptive/Counted/Numbers. A
program may depend on the setup, the sampler, the solver, the caps, the prefix and the key number, within a stated length. So the hard
problems must hold against programs with this much advice, up to 2^35.5 bits. A program is chosen before the prices and the adversary. The
form φ, which marks the tables of its state, and the bound Φ on their copies may be chosen after both.

The own steps have a fixed part, a part for each move, a part for each run that gets a reply, and a part for each run that gets 16 replies.
The setup's cap and the moves bound the numbers of these runs, since a run with a reply has taken two moves. The third part pays for the
draws of a whole session, with those made ahead for its rounds of four, and for what falls show of sessions. These draws are made once for a
session, at the first reply that one of its runs takes. The last part pays for the patches of sessions. A key generation or batch is patched
only after its commit point, at most once for each fall that its committee may still bear. By then more than twice as many of its runs have
16 replies, so half a patch for each such run is enough. A resharing is never patched. The part for each move pays for the patches of rounds
of four, for the visits of patches of sessions to later runs, and for what falls show of runs, shares, pads and padded messages. A round is
patched at each fall of a signer and closes at one fall at most. One fall has no fixed bound on its steps, calls and writes, since it closes
rounds that earlier moves opened. T holds over the whole game, and these writes count in the room. The number of all parties enters through
σ alone. A use of the setup lists the members of a committee, which takes a pass over all parties unless the setup's text inverts the map of
committees.

Premises that the six base bounds lack. Moves are tidy calls. B bounds the strings of bytes in moves and the output, so it caps signed and
forged messages, and it does not bound the strings of queries. A tidy move may hold about 2^42 bits beside them. A forgery takes under
2^15.2 bits beside its message, a key 2^14.5, a share mod q 2^15 and a share mod P 2^17 (computed), so a smaller B leaves some wins out. The
prefix has at most 257 bytes, all counts, that of all parties among them, lie under 2^256, and ε is at least 2^-1000. No premise bounds ε
from above. Once ε T reaches 1 with T read at prices 0, each family meets Follows and the bounds are void.

The hard problems. Stock ML-DSA-65 runs on ideal draws. MLWE is stated beside the random oracle H. SelfTargetMSIS has the form with the
verifier's two calls of H, and the step to the published form (Ladder.OneOracle) is not counted.

What the count leaves free.
- The adversary's own run, and the bits of replies that it reads. Replies go to it by pointer. Those to look, watch and a fall grow with the
number of moves. The machine's rule reads the adversary's time at its worst case over replies of the stated length, which is 2^128.2 bits at
2^80 moves. This rule is not followed here. The adversary is stopped after its true running time, by an argument by hand. A read in a table
costs twice the bits of its key, up to 46 steps for a place of a vector and 58 in a row of the audit. So reads in tables make the
adversary's run up to 58 times longer. The other parts of a reply are lists, which the adversary walks. They hold up to 256 parties, 38 uses
of streams, 107 outputs or the values of a key, a step or a matrix, and the lists of tags, keys, sessions, pads and padded messages grow
with the moves. No number pays for these walks. An index would cost about 2 · 91 steps a read at 2^90 moves (by hand).
- Memory. All tables stay to the end. A batch with 128 signers holds about 2^49 pairs of values, most of them drawn ahead for rounds of
four, where the programs draw the streams of the one use that pads read. Honest use takes about 2^113 pairs at 2^64 such batches. The draws
of a session are made whole at its first reply, so an adversary can force them once for each run. This makes about 2^120 pairs at 2^71 runs
and 2^138 at 2^90 moves (by hand). Beside this, the index of tags and the tables by transcript have whole written transcripts as their keys,
of up to 2^43.4 bits each at B = 2^24, and 88 more for each further bit of B.
- The text of the setup, the sampler and the solver of linear inequalities, so the claims say something only where these texts are
short. Their prices are read at their true values on all inputs: σ for a use of the setup, γ for a draw of the sampler, κ for each bit
of the solver's input, g for a Keccak permutation and ζ for a signature of the stock signer, which grows with its bound L on passes.
The solver is not linear, so κ is read at its longest input. No number here bounds κ or ζ. The proved numbers charge both to the forger
against the stock signer alone, which asks for 2^38 signatures.
- A uniform number below a bound that is no power of two is drawn exactly. The sampler is within ε of each Gaussian that Samples lists, so
each advantage gains 4 ε T. Adaptive/Counted/Numbers gives the values of ε at which this term is small, and γ is the price of such a draw.
No claim shows a sampler with such an ε at the example price γ = 2^24, and proofs/counted-reductions.md shows one on paper. The term maxRuns / 2^168 of the loss passes 2^-133, the floor of the
loss for one key, from a cap of 2^35 runs. From a cap of 2^168 on, which the premises allow, it voids all bounds.
- The walks over two states need a look-up that keeps equal values in one cell. It adds at most 9 bits to T on each path while T is at most
  2^248, and only for queries in superposition (proofs/counted-premises.md, Lemmas 1 and 4, under premises (P1) to (P3) there). No number counts it.
This limit and those on circuits stand in the header of MoulinHelped/Counted/Forgery, and they hold here too.
- The answers to queries, which have a stated price each, and twice the upkeep of the tables that queries read in superposition
(Forgery.upkeep: the room, and c 6 bits for each move). Twice the upkeep lies under 2^107 at 2^80 moves and under 2^117 at 2^90. Table 3 of
Adaptive/Counted/Numbers gives the numbers of queries from which the answers pass T or void the sums.
- The quantum reading (Cost.Superposed.Row) needs memory read in superposition for the room, which is 2^105.2 bits at 2^80 moves and
2^115.2 at 2^90. It also needs private oracles as keyed sponges, with no term. The forger against the stock signer has no circuit.

The limits of Adaptive/Statement hold here too, apart from the count of steps. Among them, the pads of four rounds come from a fresh table
for each transcript, unlike the specification, and the rule for the kind of a phase and for falling back to six rounds is left out. Also
left out are adversaries that keep the states of sponges between queries, moves that are no readings of tidy calls, and what
Adaptive/Counted/Calls cuts from replies. The step from an adversary of the game to one behind the front is by hand. It leaves out the
model's honest coordinator and the relay on bytes. The one witness that runs a batch behind the front is a path at chosen draws with three
parties (Witness/Spec). -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 1100
namespace MoulinHelped.Adaptive.Counted
open Classical Finset Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Circuit Cost.Circuit.Shape
open Cost.Data (code)
open MoulinHelped.Counted (Prices Caps Samples lent room)
open MoulinHelped.Counted (Forgery.steps Forgery.units Forgery.lends Forgery.toll)
open scoped ENNReal
variable {G : Setup}

instance : Data LowBits.Row := ⟨fun r => code (r.c, r.u)⟩
instance : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
/-- Uniform numbers at the bits of their bound, bits at one step each, matrices at 25 steps an entry, the sampler at γ steps a draw,
the setup at σ steps beside one for each bit of its input, and the solver, with its answer modulo q, at κ steps for each bit of its input.
Subroutine 6 gives the bound f of a committee modulo 256, which is exact where the committee has members, since f is at most 63 there.
A call of a hash pays g for each full block of its input and each block of its answer, where a matrix counts as 300 blocks, and a request for a signature pays ζ. -/
def library (G : Setup) (D : Val → PMF ℤ) (S : LowBits.Solver) (y : Prices) : Library where
  law
    | 0, v => (unif (Fin (v.snd.nat + 1))).map fun i => num i.val
    | 1, v => (unif (Fin (2 ^ v.snd.nat))).map fun i => num i.val
    | 2, _ => (unif Mat).map code | 4, v => (D v).map code | _, _ => pure (num 0)
  box
    | 6 => lent fun ρ => G.f ρ % 256
    | 7 => lent fun j : Party G => (G.committee j, G.point j, ()) | 8 => lent fun ρ => (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·))
    | 9 => lent fun l => modq (S.solve l) | _ => fun _ => pure (num 0)
  fee | 0, v => v.snd.size | 1, v => v.snd.nat | 2, _ => 7680 * 25 | 4, _ => y.γ | 6, v | 7, v | 8, v => y.σ + v.size | _, v => y.κ * v.size
  toll | .inl (.pair (.num 0) v) => Forgery.toll y (.inl v) | z => Forgery.toll y z

variable (x : Caps) (y : Prices) (E : Library)
/-- At most M moves, all tidy with strings of at most B bits, and an output of at most B bits. -/
def Brief (A : Adversary G Win) : Prop := Sends Call.isOra A x.M ∧ ∀ i,
  Law.Calls (fun z => ¬ z.Tidy x.B) (A i) 0 ∧ Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ x.B
/-- The register of a query of each kind, where a string is a number of at most u bits. -/
def site (j u : ℕ) : Shape := node (known (num (9 + j))) (if j = 2 then node (bits 513) (node (rows 12 (bits 44)) (bits 5))
  else .cell u (known (num 0)) (known (num 0)))
/-- The permutations that give what d reads of the answer to a query of kind j. -/
def perms (j : ℕ) (d : Need) : ℕ := squeezed (if j = 1 then 1 else 0) (match j with | 0 => bits 2049 | 1 => Circuit.answer 0 1 | _ => bits 10241) d
section
variable (c : ℕ → ℕ)
/-- Steps, uses of the setup and the sampler with one pass over a string each, permutations, and permutations for each block of a
string, from place i of the table. -/
def bill (i : ℕ) : ℕ := c i + c (i + 1) * (x.B + y.σ + y.γ) + y.g * (c (i + 2) + c (i + 3) * (x.B / 1088 + 1))
/-- The own steps and tolls: once, for each move, for each run at a party with a reply, for each such run with 16 replies, and for the
solver and the stock signer. -/
def spent (G : Setup) : ℕ := bill x y c 8 + (x.M + 1) * bill x y c 16 + min (x.M / 2) G.maxRuns * bill x y c 24 +
  min (x.M / 16) G.maxRuns * bill x y c 40 + c 32 * y.κ + c 33 * y.ζ
/-- Φ s bounds what the copies of tables hold. A move writes at most c 6 bits beside what Φ gains. -/
def Kept {Q' : Type} [Data Q'] (R' : Q' → Type) [∀ z, Data (R' z)] (M : Reduction) (φ : Shape) (Φ : Val → ℕ) (s : Val) : Prop :=
  φ.Writes keyBits (num 0) s (Φ s) ∧ Φ s ≤ room x c ∧ ∀ z : Call G, ¬ z.isOra → z.Tidy x.B → Cost.Ends R' E (2 ^ 14)
    (fun r _ => ∃ m, φ.Writes keyBits s r.1.snd m ∧ m + Φ s ≤ c 6 + Φ r.1.snd) (run E M.host (pair (code z) s)) 0
variable (A : Adversary G Win) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
  [∀ z, Data (R' z)] [Data α'] [Nonempty α']
/-- The program that the reduction M makes of the adversary A. -/
def runs : I' → Prog Q' R' α' := (M.layer E Call.isOra).run A
/-- On inputs of at most 2^20 bits and replies from below of at most ρ bits, M takes at most the own steps spent. Its replies have at most
c 1 + c 2 B bits for each move and one more, and at most c 7 for the moves that Call.spoken lists. It answers each query in the stated steps,
and each state meets ok. -/
def Takes (ρ : ℕ) (ok : Val → Prop) : Prop := M.Costs I' α' R' E Call.isOra ρ ((c 1 + c 2 * x.B) * (x.M + 1)) A (2 ^ 20) (spent x y c G)
  fun s => M.Quick (Call.Reply (G := G)) R' E Call.isOra ρ (2 ^ 18) (fun z => Forgery.steps y c z.kind (code z).size) s ∧
    (∀ z : Call G, z.spoken → z.Tidy x.B → Cost.Ends R' E ρ (fun r _ => r.1.fst.size ≤ c 7) (run E M.host (pair (code z) s)) 0) ∧ ok s
/-- M has length at most c 0 and takes these steps. -/
def Timed (ρ : ℕ) : Prop := M.size ≤ c 0 ∧ Takes x y E c A M I' R' α' ρ fun _ => True
/-- M also answers each query by a circuit in the stated units at addresses that reach the room, and with no draw by at most c 3
oracle calls. The form φ marks the tables of its state. -/
def Laid : Prop := ∃ (φ : Shape) (Φ : Val → ℕ), M.size + 16 * φ.text ≤ c 0 ∧
  (Takes x y E c A M I' R' α' (2 ^ 14) fun s => Kept (G := G) x E c R' M φ Φ s ∧ ∀ j < 3, ∀ a ≥ (room x c).size, ∀ g u,
    Wired (Forgery.lends true) a g M φ (site j u) (fun d => Forgery.units c a g j u (perms j d)) s) ∧
  Law.Pointwise Call.isOra (fun _ => true) (c 3) (M.layer E Call.isOra : Layer Unit (Call.Reply (G := G)) Win I' R' α').host
end

/-- The seed, the matrix and a vector. -/
abbrev Instance := (Common.Rho × Mat) × Vec 6 Fq
abbrev Hash : Bytes → Type := fun _ => Out
abbrev Signed := Two Hash fun _ : Bytes => Option Sig
/-- For each key: the forger (all says whether keys and shares count), the signer with a found key, the forger against the stock
signer, and the solvers of MLWE and SelfTargetMSIS. -/
structure Family where (forger : Bool → ℕ → Reduction) (signer stock mlwe sis : ℕ → Reduction)
variable (c : ℕ → ℕ → ℕ) (F : Family) (A : Adversary G Win)
/-- The numbers c 0 serve the forgers, c 1 the signer, c 2 the forger against the stock signer, and c 3 the two solvers. -/
def Costed : Prop := ∀ κ < G.maxKeys, (∀ all, Laid x y E (c 0) A (F.forger all κ) Instance Hash (Bytes × Sig)) ∧
  Laid x y E (c 1) A (F.signer κ) Instance Hash (Bytes × Sig) ∧
  Timed x y E (c 2) A (F.stock κ) Instance Signed (Bytes × Sig) (2 ^ 16) ∧
  Laid x y E (c 3) A (F.mlwe κ) Instance Hash Prop ∧ Laid x y E (c 3) A (F.sis κ) Instance Hash World.Target
/-- The distributions of p and p' lie within e of each other, beside each host whose replies have at most ρ bits. An answer of H has 2,050
bits, and a signature under 2^16. -/
def Within {Q' β : Type} {R' : Q' → Type} [∀ z, Data (R' z)] (ρ : ℕ) (e : ℝ≥0∞) (p p' : Prog Q' R' β) : Prop :=
  ∀ (σ : Type) (h : (z : Q') → σ → PMF (R' z × σ)) s, (∀ z s, ∀ r ∈ (h z s).support, (code r.1).size ≤ ρ) →
    ∀ U, (lawWith h p s).toOuterMeasure U ≤ (lawWith h p' s).toOuterMeasure U + e
/-- The programs follow the reductions of Adaptive/Statement and Adaptive/Further, run on the adversary behind the front. -/
def Follows (pre : Bytes) (S : LowBits.Solver) : Prop := ∀ κ < G.maxKeys, ∀ i : Instance, let B := (front G Win).run A
  let e (j : ℕ) : ℝ≥0∞ := x.ε * spent x y (c j) G
  (∀ all, Within (R' := Hash) (2 ^ 14) (e 0) (forgerFalls G all κ B i) (runs E A (F.forger all κ) _ Hash _ i)) ∧
  Within (R' := Hash) (2 ^ 14) (e 1) (signerFalls G κ B pre i) (runs E A (F.signer κ) _ Hash _ i) ∧
  Within (R' := Signed) (2 ^ 16) (e 2) (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerFalls G false κ B)) i) (runs E A (F.stock κ) _ Signed _ i) ∧
  Within (R' := Hash) (2 ^ 14) (e 3) (Ladder.toMlwe .rom true 55 (forgerFalls G false κ B) i.1 i.2) (runs E A (F.mlwe κ) _ Hash _ i) ∧
  Within (R' := Hash) (2 ^ 14) (e 3) (Ladder.toStmsis .rom true (forgerFalls G false κ B) i.1 i.2) (runs E A (F.sis κ) _ Hash _ i)

/-- The chance that A wins the game with falls. -/
def win (all : Bool) : ℝ := (gameFalls (stock all false)).chance ((front G Win).run A)
/-- The term for the sampler. -/
def slack (j : ℕ) : ℝ := 4 * x.ε * spent x y (c j) G
def forging (all : Bool) (κ : ℕ) : ℝ := World.rom.nma65 true (runs E A (F.forger all κ) Instance Hash (Bytes × Sig)) + slack (G := G) x y c 0
def signing (κ : ℕ) : ℝ := World.rom.nma65 true (runs E A (F.signer κ) Instance Hash (Bytes × Sig)) + slack (G := G) x y c 1 + 1 / 2 ^ 171
/-- The bounds on a forgery and on a forgery, key or share, where e pays for an input of H that begins with its own value and e' for
two messages with one μ. -/
def KeyOnlyBounds (e e' : ℝ) : Prop := win A false ≤ lossFalls G (fun κ => forging x y E c F A false κ + e) + e' ∧
  win A true ≤ lossFalls G (fun κ => forging x y E c F A true κ + signing x y E c F A κ + e) + e'
/-- The six bounds. -/
def Bounds : Prop := Sized G x.M →
  (∀ n ≤ 2 ^ 258, (∀ i, Law.Calls Call.isOra (A i) n) → KeyOnlyBounds x y E c F A (fixedPoint n x.M) (MoulinMajority.collision n x.M) ∧
    (∀ L, 814 ≤ L → L ≤ 2 ^ 64 → win A false ≤ lossFalls G (fun κ => World.rom.euf65 false L (runs E A (F.stock κ) Instance Signed (Bytes × Sig)) +
      slack (G := G) x y c 2 + 1 / 2 ^ 199 + fixedPoint n x.M) + MoulinMajority.collision n x.M) ∧
    win A false ≤ lossFalls G (fun κ => World.rom.mlwe65 (fun a t => runs E A (F.mlwe κ) _ Hash _ (a, t)) +
      World.rom.stmsis65 (fun a t => runs E A (F.sis κ) _ Hash _ (a, t)) + 2 * slack (G := G) x y c 3 + fixedPoint n x.M) + MoulinMajority.collision n x.M) ∧
  ∀ (Q : Quantum.Attacker _ _ _ Win) n d h, n + d + h ≤ 2 ^ 258 → Q.Caps Call.isOra 1 n d h → A = Q.shadow → let v := Gains.quantum n d h
    KeyOnlyBounds x y E c F A (v.search 1 (4096 * (x.M + 2)) (1 / 2 ^ 512)) (v.collide 1 (1024 * (x.M + 2)) (1 / 2 ^ 512))
/-- The hypotheses on the setup, the sampler, the caps and the prefix of the messages that a reduction signs or asks for. -/
def Given (G : Setup) (D : Val → PMF ℤ) (x : Caps) (pre : Bytes) : Prop := G.Fit ∧ 1 / 2 ^ 1000 ≤ x.ε ∧ Samples D x.ε ∧
  G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + x.M + x.B < 2 ^ 256 ∧ (∀ j, G.committee j < 2 ^ 256) ∧
  (∀ ρ, G.threshold ρ < 2 ^ 256) ∧ pre.length ≤ 257
/-- One family of programs serves all prices and adversaries. -/
def Claims : Prop := ∀ G D x pre S, Given G D x pre → ∃ F : Family, ∀ y (A : Adversary G Win), let E := library G D S y
  Brief x A → Costed x y E c F A ∧ Follows x y E c F A pre S ∧ Bounds x y E c F A
end MoulinHelped.Adaptive.Counted
