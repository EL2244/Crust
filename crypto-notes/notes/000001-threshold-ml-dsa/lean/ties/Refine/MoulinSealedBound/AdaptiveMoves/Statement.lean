import Refine.MoulinSealedBound.Moves.Statement
import MoulinMajority.Sealed.Adaptive.Moves.Statement
import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Statement
import MoulinMajority.Sealed.Adaptive.Moves.Same.Statement
/-! # The sealed game on the code, with key generation, resharing and machines that fall during the game

The machines are those of `MoulinSealedBound/Moves/Statement`: the same step of the translated code and of its hand-written caller for sealed key generation, resharing, batches, six-round online phases and key files, read through the translation of types of
`Sealed/Adaptive/Moves/Same`. All machines start honest and empty, and the attacker may let any machine fall between two calls. The set-up, the budget and the goals are those of the game on bytes with falls (`Sealed/Adaptive/Moves/Game`).
The set-up deals no signing key, so the code makes and moves each key. A call that does not return is a win. The bounds end in key-only forgery of stock ML-DSA-65 with t shown and in IND-CCA2 of the KEM with one key and r challenges.
The classical game has two phases. No claim joins it to one challenge (a factor r) or to the usual game, which needs a heuristic premise on the spread of ciphertexts. The solver calls Encaps and Decaps up to 2^8 times for each step and machine,
which passes the usual cap of 2^64 from 2^56 steps on. Forms from the stock signer's own security or from lattice problems are absent.

*Words.* A fall is an adaptive corruption. A key run is a key generation or a resharing, which moves a key. A bid is an input that needs no approval. The attacker makes n calls of the oracles, or q in superposition in d layers and h classical ones, and M
steps, falls and reads of the directory. The pace r counts its requests to start a key run at one machine. A committee with threshold T bears f = (T - 1)/2 falls.

*What a fall shows.* It shows the name, the public part and the points of each share that the code has stored. It also shows the state of the machine in the game on bytes after the same calls, at the same tables: the seed of the KEM key, the hedge,
each encapsulated secret, the names of pair keys, the approvals and the memory of each process. No erasure is used, so the fall opens all recorded runs of this machine, key runs too. This second part comes from the game on bytes by
definition. `Shown` ties it to what the code and its caller keep: approvals, shares, pair keys (two calls of the PRF for each, at most 2^67 calls over 2^59 steps), and the identifier and the count of each process. A process that the caller dropped is not live in the memory, and the converse is not claimed.
`Shown` ties nothing else of a process that runs or waits: not the shares of masks in a batch, dealt values or the kept copy of the share, and not the secret of its draw, seeds, run keys, sums that are due or buffers. An attacker can form the state of the code by running the code again
on the shown seed and hedge and the recorded calls, but no claim counts the calls of hash functions that this takes. So no bound of this file covers the read of a machine that has run a key run or a batch.
`Whole` adds the translated state of the code and of this caller to the fall. Its four bounds would cover this state if a premise on the count were proved where they have content, and it is not. A real read shows more than both games: the key
under which the module host stores shares and the other state of this module, the fresh bytes from which the specification derives seed and hedge (first bytes
in proofs/resets-moulin-majority.md), bytes that the code frees or overwrites, the stack, and the state of
the hashes inside ML-KEM. Spare keys and spare tables belong to the model. The code reads neither, and the attacker may call the tables.

*What is refused.* No answer comes to a second fall, a call at a fallen machine, a second command under one number at one machine, and a bid with a string of 2^60 bytes or more (2^58 for a key file) or with a name of another length than 64 bytes for a new party. No first
fall is refused. A fall inside a call is left out. The write of a share, its read and the message after them are one call.

*The budget and the goals* are read at the end, over all committees and keys. At most f members of each committee fall, in old committees too. Each session has a good party: a signer of a batch or any party of a key run that never falls and whose calls lie on one line, which means that
it never takes two steps with one count under one identifier. The caps on identifiers hold, and each new party starts on a public part that a machine had stored under the name in the task, which neither the caller nor the code tests. So the claims hold for plays in which all keys stay covered. With no approval,
four steps at each member of any one committee, f + 1 falls in any committee, about 2^24 steps that make identifiers, or one start on another public part void them for all keys. A forgery is a decoded signature under a sharing that a machine stored before it fell, if it did. It is excused once, in one signing set, each member
that never fell has approved one request, for any stored sharing of that key generation. So T - f approvals and f falls, also later ones, excuse it. A move needs no approval and may go to any committee of the set-up, so a key is no safer than the weakest committee. A share counts at a machine that
never fell, and only with all its values modulo q or with those of s1 and s2 modulo P. The forms with at most e forks in each session (`Few`) give a sufficient test for the budget, and they cover no further play. A copy forks also if it only replays or, after the first reply, only drops, and so does a new process that reaches the same identifier on a repeated draw.
No clock ends a session, f is not lowered to the real count of falls, and one session above e voids these forms for all keys.

*The caller* is written by hand, and the crate's own caller, the module host, does not keep its duties (by reading). This module derives seed and hedge from one string, calls the PRF on them and on each stored share under a store key, reads a key file at each start of a new party, and opens a phase on an
approval that names the sharing alone. Here an approval names the signers and the attempts (`MoulinSealedBound/Statement` gives a step by hand for these). It also names the public key, the committee and the key
generation, and not the sharing, so approvals under different names of sharings of one key in one committee open phases and excuse together. So no run through this module is a play of this game.
The crate also allows a machine in both committees of a move. The game with falls in proofs/resets-moulin-majority.md lets a party that falls before its key is
listed list any key, and the specification draws new keys of the KEM for each committee. Here all keys are honest and listed at the
set-up. So a machine that falls first and then enters a committee with a key of the attacker's choice is not played, neither before a key generation nor before a move.

*The step from the code to bytes* costs one event, a ciphertext with two secrets that one machine made for one party, which the bounds on bytes pay. No term
pays for the two first bytes of the hash of a task, and the bounds have no cap of 256 committees, as the static ones do.

*Work* and memory of the solvers are not counted, and they void the bounds long before the terms of the layer do. All figures are by hand, for 256 machines in two committees of 128, 2^23 keys, 2^59 steps and 2^128 calls. As written a solver against
ML-DSA takes over 2^186 steps from r = 1 on, with no fall and no call of the attacker. This voids a single key at the core-SVP estimates for ML-DSA-65, 181.0 bits and 164.3 bits in superposition. The simulator as written has no figure at these counts, so no range is
given in which the solvers as written have content. No code is given for the choices of the relay, for the cut of strings into parts, for the direction of a pair under its labels, or for tests of equality on infinite lists of values. No sampler is joined for the
draws of streams that give a shown dither or shown wide integers, so these draws have no price as written. With indexed tables, which are not written, a solver takes about 2^124 steps of its own, at the example prices of a count for another game that is not
joined. Before any call is answered, this leaves 2^-33.7 in sum over 2^23 keys at 181.0 bits, and 2^-17.0 at 164.3 bits if these steps are classical (2^-30.3 and 2^-13.6 or more by the formula of that count). About 2^116.6 classical calls on streams void the
first sum, and 2^98.9 calls in superposition the second. At 2^128 calls the first sum is 2^-10.7 for short calls, 2^-3.6 for ExpandA and void for XOF and PRF, and the second is void, so at this count the whole bound may say nothing. The quantum solvers need quantum-accessible
memory and keep private random oracles, with no term, and a keyed function of 256 bits in their place voids the sum. `Algorithm` in this folder names their circuits. The specification gives a committee one key, so 2^23 keys in committees of 128 take
2^30 machines. There the named simulator leaves 2^-12.6 or more at 181.0 bits and nothing at 164.3, and the terms of the KEM are larger.

*The terms.* The premises cap M and the number of machines at 2^59 in sum, keys at 2^23 and calls at 2^258. The reductions program the random oracles, also at a fall, after their use. Each key costs the advantage of the forger at 1.07 times the power
511/512, plus 2^-133. The error of the check is about 2^-135 at the least cap on runs (2^-255 at T = 3), and no premise bounds this cap above. The terms of the KEM run over all ordered pairs of machines, and they lead all terms but those for ML-DSA. The pace r is a premise
that approvals do not give where processes are copied. Each attacker meets it at r = M, so only this column is free of it. One key and one move need r = 2. At r = 1 no key moves, but for tags that the network guesses or gets through the KEM (by reading).
No claim computes a rate or an advantage for ML-KEM, which is not translated code. Its three calls are the functions of `K`, which call none of the oracles, where the real ones read SHA3-512, SHAKE128 and SHAKE256 as Hash, ExpandA and H do.
`Fits` asks for ciphertexts of 1,568 bytes under each byte string as key. Table 1 reads the advantage for each place in two ways, which are both conventions: as a search on the 32 bytes of coins, and against the core-SVP estimate for ML-KEM-1024 (252.6
bits, and 229.2 in superposition; security/margins.md, Table 2), with a step or a gate as one unit. The second reading leads. Failures take the rate of ML-KEM-1024, and equal ciphertexts a heuristic 2^-256. With the failure rate in the place of 2^-256,
repeats cost 2^-24.8 at r = 2^59.

*The quantum bounds* have the form √p ≤ √(x + rest) + root. They take a premise on the spread of ciphertexts and secrets of the KEM that nobody can test. The root holds about 2 (0.47 ln d + 1) times the root of the advantages in IND-CCA2, summed over all
ordered pairs in each of 6 J + 9 families of solvers for a walk of J steps. Their rows give the whole bound at key-only advantages 0, spreads of 2^-255 and 2^-249, q = h = 2^128 and d = 2^32. It is void once 48 d q or 12 d h times the count of places, r for each ordered
pair, reaches 2^256, so the depth is a factor on classical calls too. Among 256 machines at r = M this is from q = d = 2^49.4 on at h = 2^128, and at q = d = 2^64 from h = 2^113.4 on (2^149.4 at r = 2^23). It is also void from 2^71 places on at the lattice estimate, from 2^167 queries and calls on, and at a spread of 2^-175 from 23 machines on. A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key).

Table 1. The advantages and guesses of the KEM, and the whole quantum bound, among 256 machines, by hand. Each cell has the lattice estimate first and then the search.

| Reading | r = M = 2^59 | r = 2^23 | r = 1 |
|-|-|-|-|
| Classical, the solver as written | void, void | 2^-9, 2^-30.4 | 2^-49.6, 2^-71 |
| Classical, at the work with indexed tables | 2^-8.4, 2^-29.8 | 2^-44.4, 2^-65.8 | 2^-67.4, 2^-88.8 |
| Classical, a call as 2^18 steps or as one trial | 2^-31.6, 2^-53 | 2^-67.6, 2^-89 | 2^-90.6, 2^-109.7 |
| Quantum, a query for streams at 2^42.2 gates, with indexed tables and no added depth | void, void | 2^-10.9, 2^-24.7 | 2^-33.9, 2^-47.7 |
| Quantum, a query at 2^21 gates | void, 2^-9.2 | 2^-32.1, 2^-45.2 | 2^-55.1, 2^-68.2 |

The priced row keeps d = 2^32. If the answer adds depth, 2^18 trials in sequence, the search leads and gives void, 2^-6.7 and 2^-29.7. With a scan of 2^59 shown draws for each query both readings are void but at r = 1,
where they give 2^-8.1 and 2^-21.9 if the scan adds no depth. So at r = M, at the work with indexed tables, the classical bound has 2^-33.7 for ML-DSA before any call is
answered and 2^-8.4 for the KEM at 2^128 calls (2^-29.8 by the search), and the quantum bound is void.

*Limits.* Those of `Sealed/Adaptive/Moves/Game`, `Statement`, `Quantum/Statement` and `Algorithm/Statement` hold, and these files derive the figures. Those of `MoulinSealedBound/Moves/Statement` on the caller, on committees and on oracles hold too, apart from static corruption and the two points on the step to bytes. Hashes, streams and secrets of the code are hand-written models, streams of ExpandA are full, and a call at the label of the tie weights counts twice.
Seeds and hedges are uniform and serve no other call. All KEM keys come from the honest generation, one for each machine for life. Each committee has one description, fixed before the oracles, and no machine sits in two. The caller makes the calls named there and no other, keeps old shares in use, and reads no key file. Approvals of key runs, reports,
expiry, the coordinator's code and strong forgery are outside. H is cut at 256 bytes. No claim says that a history of the specification with a move is a run of this game. `Witness` meets the premises for a toy KEM and words of 64 bits, and shows no bound below 1. Each of the 39 mutants of the Rust code marked kill in keys-mutants.tsv, moves-mutants.tsv and confirm-mutants.tsv (code/moulin/majority) breaks a lemma of `Refine/MoulinMajority` or `Refine/MoulinSealed`, which `Main` imports, so they do not test the claims of this file apart from these lemmas. -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Adaptive.OnBytes.Superposed (Walk Spread)
open scoped ENNReal
variable {G : Setup} {α : Type} (T : Site)

/-- A command or a bid, as the machines of the static game on the code take them. -/
abbrev Given (G : Setup) := Command (oldTypes (G := G) ∅ Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Making.Bid
/-- The strings of a bid are short, and a new party is given a name of 64 bytes, as in the static game. -/
abbrev Short (x : Given G) : Prop := Moves.Short x
/-- The approvals, the stored shares and the processes of the code. -/
abbrev Bench (G : Setup) := Moves.Bench (G.static ∅)
/-- Calls of the oracles and of the spare tables, a read of the directory of keys, a command or a bid at machine i, and the fall of machine i. -/
inductive Call (G : Setup) | ora (z : Ora) | fn (f : Fun) | spare (x : Spot G ⊕ More G) | key (j : Party G) | step (i : Party G) (run : ℕ) (x : Given G) | fall (i : Party G)
abbrev Call.Reply : Call G → Type
  | .ora z => z.Ans | .fn f => f.Ans | .spare x => Two Spot.Ans More.Ans x | .key _ => Bytes | .step .. => Option (Said G) | .fall _ => Option ((Store G × Desk G) × List (Bytes × KeyInfo × Vals))
def Call.isOra : Call G → Bool | .ora _ | .fn _ | .spare _ => true | _ => false
/-- The starts of key generations and resharings at machine i. -/
def Call.makes (i : Party G) : Call G → Bool | .step j _ (.inr (.open _ task ..)) => decide (j = i) && part task 1 ∈ [[1], [3]] | _ => false
/-- All machines start honest, so the attacker starts with nothing. -/
abbrev Adversary (G : Setup) (α : Type) := Unit → Prog (Call G) Call.Reply α

/-! ## A machine -/
/-- The descriptions as the static game reads them. No step of the code reads the further byte or the set of corrupt parties. -/
def old : MoulinMajority.Sealed.OnBytes.Moves.Making.Site := T.static fun _ => 0
variable (X : Tables)
/-- One step of the code at machine i, or none if a call does not return. It is the step of the static game on the code, which reads the public keys, the seed of the KEM key and the hedge. -/
def coded (i : Party G) (s : Store G) (d : Bench G) (x : Given G) : Option (Said G × Bench G) :=
  (Moves.step (old T) X s.2.pk i s.2.seed s.1.2 d x).map fun y => (y.1.up, y.2)
/-- The name, the public part and the points of each share that the code has stored. -/
def kept (d : Bench G) : List (Bytes × KeyInfo × Vals) := d.shares.map fun x => (Rust.bytes x.2.public.name.val, x.1.up, Keys.pointsOf x.2)
/-- The same for the memory of the game on bytes. -/
def recorded (d : Desk G) : List (Bytes × KeyInfo × Vals) := d.named.map fun z => (z.1, z.2.1, z.2.2.1)
/-- Programs that call the spare tables of the game on bytes, which the code does not read. -/
abbrev Spare (G : Setup) := Prog (Spot G ⊕ More G) (Two Spot.Ans More.Ans)
/-- The oracles of the game on bytes at these tables. -/
def reading : (z : Octet G) → Spare G (Octet.Ans G z) | .inl z => pure (X.ora z) | .inr (.inl f) => pure (X.fn f) | .inr (.inr x) => .ask x .ret
/-- The state of machine i in the game on bytes, from the store s after the calls l, newest first. -/
def memory (i : Party G) (s : Store G) : List (Given G) → Spare G (Store G × Desk G)
  | [] => pure (s, {})
  | x :: l => do (·.1.2) <$> (((onBytes T X.K G).step i 0 (upBidden x) () (← memory i s l)).serve ((onBytes T X.K G).link (fun _ => False) i) s.2.pk).via (reading X)

/-! ## The game -/
/-- The record of commands, answers and falls as the goals of the game on bytes read it, the directory, the first stores, the machines, and the calls that each machine took. -/
structure World (K : MoulinMajority.Kem) (G : Setup) where
  (log : Log (layered (gear K G))) (pk : Party G → Bytes) (store : Party G → Store G) (bench : Party G → Bench G := fun _ => {})
  (taken : Party G → List (Given G) := fun _ => []) (broke : Bool := false)
def World.move : (x : Call G) → World X.K G → Spare G (x.Reply × World X.K G)
  | .ora z, w => pure (X.ora z, w)
  | .fn f, w => pure (X.fn f, w)
  | .spare x, w => .ask x fun y => .ret (y, w)
  | .key j, w => pure (w.pk j, w)
  | .step i run x, w => pure (if Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      match coded T X i (w.store i) (w.bench i) x with
      | some y => (some y.1, { w with log := w.log.add (.step i run ((upBidden x).map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2
                                      taken := update w.taken i (x :: w.taken i) })
      | none => (none, { w with broke := true })
    else (none, w))
  | .fall i, w => if w.log.Corrupt i then pure (none, w) else
      (fun s => (some (s, kept (w.bench i)), { w with log := w.log.add (.corrupt i) })) <$> memory T X i (w.store i) (w.taken i)
/-- The state as the goals read it: the record and the stored shares. -/
def World.read {K : MoulinMajority.Kem} (w : World K G) : Config (layered (gear K G)) :=
  ⟨w.log, fun i => (w.store i, { named := (kept (w.bench i)).map fun y => (y.1, y.2.1, y.2.2, ⟨fun _ => none, ∅⟩) }), w.pk⟩
/-- The attacker's run after the set-up of the game on bytes has given y. -/
def run (A : Adversary G α) (y : (types G Unit).Pub × (Party G → Store G × Desk G) × (Party G → Bytes)) : Spare G (α × World X.K G) :=
  (A ()).serve (World.move T X) { log := ⟨y.1, []⟩, pk := y.2.2, store := fun i => (y.2.1 i).1 }
/-- A call does not return, or the goal is reached. The goals call H and ExpandA alone. -/
def play (win : Goal (layered (gear X.K G)) α) (A : Adversary G α) : Spare G Prop := do
  let (a, w) ← run T X A (← (onBytes T X.K G).setup.via (reading X))
  pure (w.broke ∨ (← ((win a w.read).via (T.oracle (fun _ => []) fun _ => [])).via (reading X)))
/-- The chance of this, over the tables and the spare tables. -/
def chance (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (gear K G)) α) (A : Adversary G α) : ℝ :=
  upper fun d => lazy (laws Spot.law More.law) (play T (tablesOf K r d) win A) (fun _ => none) True

/-! ## The claims -/
/-- Each call passes on to the game on bytes with falls, but for bids that Short refuses. -/
def lift (K : MoulinMajority.Kem) (G : Setup) (α : Type) :
    Quantum.Code Unit (Call.Reply (G := G)) α (Start (gear K G)) (Threshold.Move.Reply (S := onBytes T K G)) α where
  σ := Unit
  first _ := pure ((), ())
  host
    | .ora z, s => .ask (.oracle (.inl z)) fun y => .ret (y, s)
    | .fn f, s => .ask (.oracle (.inr (.inl f))) fun y => .ret (y, s)
    | .spare x, s => .ask (.oracle (.inr (.inr x))) fun y => .ret (y, s)
    | .key j, s => .ask (.ideal none j) fun y => .ret (y.getD [], s)
    | .step i run x, s => if Short x then .ask (.step i run (upBidden x)) fun y => .ret (y.map (·.1), s) else pure (none, s)
    | .fall i, s => .ask (.corrupt i) fun y => .ret (y.map fun m => (m, recorded m.2), s)
  last a _ := pure a
/-- The attacker as one of the game on bytes. -/
def lifted (K : MoulinMajority.Kem) (A : Adversary G α) : Threshold.Adversary (onBytes T K G) α := (lift T K G α).run A
/-- Committees have 3 ≤ T ≤ N ≤ 128, the small parameter set, the indices from 1 to N and 96 free bytes, the KEM has the lengths of ML-KEM-1024 and its keys pass their test, and words have 64 bits. -/
structure Suits (G : Setup) (K : MoulinMajority.Kem) : Prop where
  (fit : G.Fit) (dense : ∀ ρ, (G.members ρ).image G.point = Icc 1 #(G.members ρ)) (context : ∀ ρ, (T.context ρ).length = 96) (sized : Refine.Moulin.Sized K)
  (valid : ∀ x, K.key (K.gen x).1) (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) (T : Site) K r, Suits T G K →
  (∀ A : Adversary G _, chance T K r forged A ≤ reach T K forged (lifted T K A)) ∧ ∀ A : Adversary G _, chance T K r exposed A ≤ reach T K exposed (lifted T K A)
/-- The same tables, with the spare tables e. -/
def spared (e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x) : (z : Octet G) → Octet.Ans G z | .inl z => X.ora z | .inr (.inl f) => X.fn f | .inr (.inr x) => e x
/-- At all tables and spare tables, after each set-up, and for each set S: the chance that a call does not return, or that the attacker's output, the record of all words and falls and the names, public parts and points of all
stored shares lie in S, is at most the chance on bytes that they lie in S or that a machine has made one ciphertext with two secrets. So where that event has no chance, each call returns and the two laws are one. -/
def Says : Prop := ∀ (G : Setup) (α : Type) (T : Site) (X : Tables) e (A : Adversary G α) (S : Set (α × Log (layered (gear X.K G)) × (Party G → List (Bytes × KeyInfo × Vals)))),
  Suits T G X.K → ∀ y ∈ (fixed (spared X e) (onBytes T X.K G).setup).support,
  (fixed e (run T X A y)).toOuterMeasure {r | r.2.broke ∨ (r.1, r.2.log, fun i => kept (r.2.bench i)) ∈ S} ≤
    (fixed (spared X e) ((lifted T X.K A (y.1, fun _ => none)).serve (modelOnBytes T X.K G).answer ⟨⟨y.1, []⟩, y.2.1, y.2.2⟩)).toOuterMeasure
      {r | (r.1, (asRead r.2).log, fun i => recorded (r.2.state i).2) ∈ S ∨ Twice (asRead r.2)}
/-- The pair keys of a share of committee ρ at machine i, by index. -/
def keyRow (ρ : ℕ) (i : Party G) (k : Party G → Dig) : Bytes := (List.range #(G.members ρ)).flatMap fun p => if p + 1 = G.point i then List.replicate 64 0 else
  ((G.members ρ).filter (G.point · = p + 1)).min.elim (List.replicate 64 0) fun j => List.ofFn (k j)
/-- The identifier of a process of the code, the count of its calls under it, and whether the caller has dropped it. -/
def label : Moves.Seat (G.static ∅) → Option Dig × ℕ × Bool
  | .making _ _ rid age | .moving _ _ _ rid age => (rid, age, false) | .using e _ => (e.rid, e.age, e.stands matches .dropped)
/-- The memory m holds these parts of the state d of the code and its caller: approvals, names, public parts and points of shares, their pair keys by two calls of the PRF for each key, and for each process its identifier and its count.
A process that the caller dropped is not live in m. -/
def Holds (e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x) (i : Party G) (d : Bench G) (m : Store G × Desk G) : Prop :=
  m.2.armed = d.armed.map upRequest ∧ kept d = recorded m.2 ∧
  List.Forall₂ (fun x z => ∃ k, Rust.bytes x.2.pair_keys.val = keyRow (G.committee i) i k ∧ ∀ j,
    fixed (spared X e) (Prod.fst <$> ((keyOf i m.1.1.1 j (z.2.2.2 j)).serve (Purse.use (gear X.K G) i) m.1.2).via (T.oracle (fun _ => []) fun _ => [])) = .pure (k j)) d.shares m.2.named ∧
  ∀ p, Option.Rel (fun s a => (label s).1 = (if a.proc.depth = 0 then none else some a.proc.rid) ∧ (label s).2.1 = a.proc.age ∧ ((label s).2.2 → a.proc.live = false)) (d.procs p) (m.2.procs p)
/-- On each path and at each machine, the memory that a fall shows holds these parts of the state of the code, unless the machine has made one ciphertext with two secrets. -/
def Shown : Prop := ∀ (G : Setup) (α : Type) (T : Site) (X : Tables) e (A : Adversary G α), Suits T G X.K → ∀ y ∈ (fixed (spared X e) (onBytes T X.K G).setup).support,
  ∀ r ∈ (fixed e (run T X A y)).support, ∀ i, ∀ m ∈ (fixed e (memory T X i (r.2.store i) (r.2.taken i))).support,
    (∀ a ∈ m.1.2.made, ∀ b ∈ m.1.2.made, a.1 = b.1 → a.2 = b.2) → Holds T X e i (r.2.bench i) m
/-- The falls that a committee bears and e forks stay below its threshold. -/
def Few (G : Setup) (e : ℕ → ℕ) : Prop := ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ
/-- The goals with a count of forks in the place of the budget: at most f falls in each committee, and in each session at most e parties that never fell and fork, among its signers or, in a key run, its first committee. -/
def forgedFew {W : Gear G} (e : ℕ → ℕ) : Goal (layered W) Claim := fun f g => do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)
def exposedFew {W : Gear G} (e : ℕ → ℕ) : Goal (layered W) (Guess G) := fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)
/-- A win on the code with few forks costs no more than a win on bytes, which is one within the budget, the caps and the trust, or a ciphertext with two secrets
that one machine made for one party. -/
def Borne : Prop := ∀ (G : Setup) (T : Site) K r e, Suits T G K → Few G e →
  (∀ A : Adversary G _, chance T K r (forgedFew e) A ≤ reach T K forged (lifted T K A)) ∧ ∀ A : Adversary G _, chance T K r (exposedFew e) A ≤ reach T K exposed (lifted T K A)
/-- At most M steps, falls and reads of the directory. Each machine is asked to start at most r key runs. -/
def Paced (A : Adversary G α) (M r : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls (Call.makes i) (A ()) r
/-- Forgery on the code, within the budget or with few forks, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K ρ n M r (A : Adversary G _), Suits T G K → Fits (gear K G) (n + 4 * M + G.n) (M + G.n) → Law.Calls Call.isOra (A ()) n → Paced A M r →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run (lifted T K A)
  let bound := lossFalls G (fun κ => World.rom.nma65 true (forgerFallsLate G false κ ((unlayer (gear K G) (forging G)).run B)) + fixedPoint c (moves m)) +
    collision c (moves m) + addedTerm (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm judged (pairs G) r B c + byteTerm K G
  chance T K ρ forged A ≤ bound ∧ ∀ e, Few G e → chance T K ρ (forgedFew e) A ≤ bound
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K ρ n M r pre (A : Adversary G _), Suits T G K → Fits (gear K G) (n + 4 * M + G.n) (M + G.n) → Law.Calls Call.isOra (A ()) n → Paced A M r →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run (lifted T K A)
  let bound := lossFalls G (fun κ => resigned G ((unlayer (gear K G) (naming G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm (.counted (n + 4 * M + G.n)) G (own G m) m + kemTerm sighted (pairs G) r B c + byteTerm K G
  chance T K ρ exposed A ≤ bound ∧ ∀ e, Few G e → chance T K ρ (exposedFew e) A ≤ bound
/-- A quantum attacker on the code, and the same attacker with its registers, slots and layers as one on bytes. -/
abbrev Foe (G : Setup) (α : Type) := Quantum.Attacker Unit (Call G) Call.Reply α
def raised (K : MoulinMajority.Kem) (A : Foe G α) : Superposed.Foe T K G α := A.inside (lift T K G α)
/-- The premises, for q queries in superposition in d layers and h classical calls. The last three are those on the KEM in the claims on bytes. -/
def Met (K : MoulinMajority.Kem) (w : Walk) (fin : α → Seats (gear K G) → Moulin.Proof.Box.X Bool) (r : ℕ) (A : Foe G α) (c s : ℝ) (q d h M : ℕ) : Prop := let n := Superposed.reads G h M
  Suits T G K ∧ Fits (gear K G) (2 * (q + d + h) + 4 * M + G.n) (M + G.n) ∧ A.Caps Call.isOra 1 q d h ∧ Paced A.shadow M r ∧ Spread K c s ∧
    Superposed.Holds w (kit (gear K G) (pairs G) r) fin (raised T K A) q n ∧ (8 * d * q + n : ℝ) * (2 / 2 ^ 256) < 1
/-- Forgery on the code, within the budget or with few forks, against calls in superposition. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K ρ r (A : Foe G Claim) w c s q d h M, Met T K w judged r A c s q d h M →
  let near (p) := Superposed.Close w K G r c s q d h M p true fun κ =>
    World.rom.nma65 true (forgerFallsLate G false κ ((unlayer (gear K G) (forging G)).run ((relay T K G _).run (raised T K A).shadow)))
  near (chance T K ρ forged A.shadow) ∧ ∀ e, Few G e → near (chance T K ρ (forgedFew e) A.shadow)
/-- Keys and shares on the code, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K ρ r (A : Foe G (Guess G)) w c s q d h M pre, Met T K w sighted r A c s q d h M →
  let near (p) := Superposed.Close w K G r c s q d h M p false (resigned G ((unlayer (gear K G) (naming G)).run ((relay T K G _).run (raised T K A).shadow)) pre)
  near (chance T K ρ exposed A.shadow) ∧ ∀ e, Few G e → near (chance T K ρ (exposedFew e) A.shadow)
end Refine.MoulinSealedBound.AdaptiveMoves
