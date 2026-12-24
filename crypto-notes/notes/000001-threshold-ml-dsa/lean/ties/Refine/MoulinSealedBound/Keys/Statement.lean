import Refine.MoulinSealedBound.Statement
import MoulinMajority.Sealed.OnBytes.Keys.Statement
/-! # The sealed game on the code, with key generation

The attacker holds the network, the coordinator and the corrupt parties. At honest parties of one committee it makes the public calls of sealed key generation, sealed batches
and online phases: it names the task, the period and the seed of each draw, copies any process between two calls, and starts new ones. No signing key comes from a set-up. The oracles are
drawn whole, and a call that does not return is a win. While each session has a good party and the caps hold, a forgery or a found secret costs what it costs in the game on bytes.
The budget and the cap of 2^23 identifiers of key generation stand in the goal and range over all sessions of all keys, so the attacker can void the claims for all keys: by copies of each honest member of one
session, or by about 2^24 steps at one honest machine, since key generation needs no approval here. No claim bounds the chance of such a break.

*The terms that lead.* The key-only term is not computed. It is to be read for each key at the work of the forger, which holds that of the relay, and at 2^23
keys it leads. By the linear rule for lattice attacks in security/margins.md, a heuristic, in the model Gates with a call as 2^18 gates, it is about 2^-58 for
one key and 2^-35 for 2^23 keys at 2^128 classical calls, or 2^-34 and 2^-11 with the 2^151.3 blocks of the relay. Over 2^23 keys it is void from about 2^162
calls, or 2^139 with the relay. In the model Core these four figures over 2^23 keys are 2^-30, 2^-6.5, 2^157 and 2^134. In the model Depth 2^40, whose depth
counts gates and not layers of calls, it is about 2^-20 for 2^23 keys (2^-18 at four calls for each call), and void from about 2^147 calls, or 2^124 with the
relay. These figures, and those at the work of the solvers, take indexed tables and one pass over each stream, a form that is not written. As written the relay
alone takes over 2^47 steps for a call on a stream of a pair, which at one gate a step voids the sum over 2^23 keys from about 2^133 such classical calls and
2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or 2^133 and 2^115 for one key). The reduction wraps its processes and scans its lists at each step like
that of `OnBytes/Reduction`, which takes over 2^176 steps at 2^59 steps of the attacker, by hand, and so voids such a sum from about 2^53 steps at the core-SVP estimate
of 181.0 bits and from about 2^47 at 164.3 bits with a quantum sieve. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from
about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. Read as written, the
tables of these oracles void the sum from about 2^79 classical calls and the term of one key from about 2^91, with no step. Among the other terms those of the KEM lead at
a start in each step. S counts the
requests to start a key generation, refused ones included, and nothing caps it below the 2^59 steps. By hand, among 256
machines: a search for coins gives each of the two advantages about 2^-69 at 2^128 classical steps and
2^-35 at 2^128 quantum steps in depth 2^32 for S = 2^59, and 2^-97 and 2^-63 for S = 2^31. The solvers also carry the work of the relay, 2^151.3 blocks at 2^128
calls (the price of calls on a spare table in a circuit; classical calls on the code cost 2^149.4 blocks, or 2^150.3 permutations of SHAKE256, so each classical
figure with the relay is one to two bits smaller here and each such void comes as much later), and with a
block as one step these figures become 2^-46 and 2^-12, and 2^-74 and 2^-40. The quantum figures take the depth of the solvers as that of the attacker. The four layers of their circuits for each layer make them 2^-10 and 2^-38, and streams filled by prefix sums cost about one bit more. A pass in sequence over the 2^22 words of a stream, at one gate for a word, costs 13 bits in all, which voids the quantum bounds at S = 2^59 and leaves 2^-27 at S = 2^31. These bits also move the comparison with the lattice problem toward the search. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. At 2^59 starts and the depth of the attacker the search then gives each advantage 2^-39 and 2^-7, or 2^-21 and a void. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^97 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). The step to one key and one challenge costs a factor 2^75 and 2^47 in all, 2^16
beyond these figures. Failures at the rate 2^-174.8 cost 2^-99 and 2^-127, and repeats cost
at least 2^-103 and 2^-131, at the least spread 2^-256. A generic search alone gives the key-only term over 2^23 keys about 2^-73 classically and 2^-36 in depth 2^32, or 2^-50 and 2^-14.5 at these blocks, in four layers for each layer (2^-3.5 with the pass in sequence). The other classical terms are about 2^-110 at 2^23 keys, so 2^-133 and 2^-146 for each key are no margin of the code. The hashes inside ML-KEM count as apart from H, Hash, XOF and PRF.

*Oracles.* Bytes of the tables that no game draws are free, but for the streams of SHAKE128, which are made to hold 256 values in 1,344 bytes. Hashes, streams and secrets of the code are hand-written models,
and each stream of ExpandA is full, with no term.

*Machines.* Each has a uniform seed for its ML-KEM key and a uniform hedge, corrupt machines too, which serve no other call, committee or protocol. The bytes of the committee list the keys of its
members, and its 96 free bytes are fixed ahead, so all key generations share one task. ML-KEM is not translated code: its three calls are the functions of K, apart from the oracles, with the
limits and terms of `RealKem/Layer` and `RealKem/Statement`. The tie weights have an oracle of their own, which the attacker calls by name. XOF at their label is then unread, so an attacker
with XOF alone pays two calls for one at this label. The first message is shown as the nonce and whole ciphertexts, and a store shows the public part and the name of the share.

*The caller* keeps the duties of the game without key generation on tasks, approvals, failures and lengths, and these. It starts key generation at members alone. It writes each share that
a call returns before the message leaves, in one step here, reads it back, and finds it by the name in a task. It keeps the identifier of the key generation beside the share and matches
approvals on it, not on the name, where the crate names the stored sharing and returns no identifier. It gives the reply after the share to confirm and says nothing on it, gives a key generation nothing but replies, and drops one that has failed. It makes the calls named here
and no other on a share, its pair keys, a batch, the seed of the KEM key or the hedge: so no run without the layer, no spend and no key file, which the crate asks for after confirm, and no call of
KeyGen::unsealed, of the inner key generation, of pairs::decapsulate or of Reshare.
An approval names the signing set and the attempts, where the crate asks for the message and the sharing alone. A caller of the crate's kind meets this if it approves at the first request, at up to twice the steps (by hand).
This step also covers a caller that matches on names, but then approvals under different names of one key generation and one key excuse together. An approval excuses also if no machine acts on it. The crate asks that sessions and approvals expire, and here none does, so an expired or withdrawn approval still excuses.

*Outside.* Resharing, a second description of a committee, reports, claims on torn or unequal shares, the clock, the coordinator's code and strong forgery. The limits of `OnBytes/Keys/Game` and
`OnBytes/Keys/Statement` hold here too: at most 2^59 steps, H cut at 256 bytes, a verifier on decoded signatures, a forger that sees all of t, no count of work, and quantum bounds that are empty once calls times layers
reach 2^251 or from about 2^168 classical calls. `Keys/Algorithm` names the circuits in the quantum bounds, and `Keys/WitnessRun` has one degenerate run to a signature. No run within the premises of the bounds
is shown to store a share, none passes the first message beside a corrupt member, and the goal on secrets is not shown won. The search for coins leaves out the
lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search loses
11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP
estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still
leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more
challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Rest upper slice Laid part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α : Type} (T : Site)

/-- Calls of the oracles, a read of the directory of keys, and a command or a bid at machine i. -/
inductive Call (G : Setup) | ora (z : Ora) | fn (f : Fun) | key (j : Party G) | step (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Bid)
abbrev Call.Reply : Call G → Type | .ora z => z.Ans | .fn f => f.Ans | .key _ => Bytes | .step .. => Option (Said G)
def Call.isOra : Call G → Bool | .ora _ | .fn _ => true | _ => false
def Call.makes : Call G → Bool | .step _ _ (.inr (.open _ task ..)) => part task 1 = [1] | _ => false
/-- The attacker gets the seeds and the hedges of corrupt machines. -/
abbrev Adversary (G : Setup) (α : Type) := (Party G → Option (Dig × Dig)) → Prog (Call G) Call.Reply α

/-! ## A machine -/
/-- A key generation that runs or waits for its last reply, with its identifier and the count of its calls, or a process of the game without key generation. -/
inductive Seat (G : Setup) | making (s : sealed.party.KeyGen) (stored : Bool) (rid : Option Dig) (age : ℕ) | using (e : MoulinSealedBound.Seat G)
structure Bench (G : Setup) where
  (armed : List (Request (types G Unit)) := []) (shares : List (KeyInfo × committee.Share) := []) (procs : ℕ → Option (Seat G) := fun _ => none)
/-- The public part of a share that the run rid made. -/
def keyOf (rid : Dig) (s : committee.Share) : KeyInfo :=
  ⟨code rid, code rid, T.home, block 32 (bytes s.public.key.bytes.val) 0, fun n => ((s.public.key.t.val.map (·.val)).getD n 0 : ℕ)⟩
/-- Its points. -/
def pointsOf (s : committee.Share) : Vals := fun n =>
  ((((show alloc.vec.Vec U64 from s.mod_p).val.map (·.val)).getD n 0 : ℕ), (((show alloc.vec.Vec U32 from s.mod_q).val.map (·.val)).getD n 0 : ℕ))
variable (X : Tables) (pk : Party G → Bytes) (i : Party G) (seed hedge : Dig) (d : Bench G)
/-- The first call. If the code refuses a committee whose keys differ, starts on a task that the game on bytes does not read, or sends a first message of another length
than a nonce and, in key generation, a ciphertext for each other member, the attacker wins. -/
def opens (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (u : Dig) : Option (Said G × Bench G) := letI := X.ext
  let refused := some (({} : Said G), d); let shape := (decodeParts task).bind (T.shape (G := G))
  if d.procs p ≠ none ∨ i ∉ G.members T.home then refused else after (committee.Committee.read (slice (T.bytes pk))) fun
  | none => if (T.setting pk).Apart then none else refused
  | some c => after (sealed.Source.new (arr _ u) (arr _ hedge) ⟨BitVec.ofFin period⟩) fun source =>
    if part task 1 = [1] then after (sealed.party.KeyGen.start c (arr _ seed) (slice task) source) fun
      | .Ok (s, m) => let y := bytes m.val
        if shape = some (.keygen T.home, []) ∧ y.length + 1568 = 64 + 1568 * #(G.members T.home) then
          some ({ word := .nonce (block 64 y 0), cts := (List.range ((y.length - 64) / 1568)).map (block 1568 (y.drop 64)) },
          { d with procs := update d.procs p (some (.making s false none 0)) }) else none
      | .Err _ => refused
    else match d.shares.find? fun x => bytes x.2.public.name.val = part task 5 with
      | none => refused
      | some (key, share) => after (sealed.party.PrepareEither.start share (slice task) source) fun
        | .Ok (s, m) => match shape with
          | some (.batch S _ K, _) => if m.val.length = 64 then some ({ word := .nonce (block 64 (bytes m.val) 0) },
              { d with procs := update d.procs p (some (.using ⟨.batch S key K, none, 0, .batch s⟩)) }) else none
          | _ => none
        | .Err _ => refused
/-- A later call on process p. -/
def feeds (p : ℕ) : Seat G → Feed → Option (Said G × Bench G) := letI := X.ext; fun
  | .making s stored rid age, .reply y =>
    let mark (rid : Option Dig) := rid.map (MoulinMajority.Task.keygen T.home, ·, age); let next (rid : Option Dig) := if rid.isSome then age + 1 else 0
    let ends := some ({ mark := mark rid }, { d with procs := update d.procs p (some (.using ⟨.keygen T.home, rid, next rid, .dropped⟩)) })
    if stored then after (sealed.party.KeyGen.confirm s (slice y)) fun _ => ends else after (sealed.party.KeyGen.round s (slice y)) fun (r, s) =>
      let id := Refine.MoulinSealed.digest s.inner.ch.session
      match r with
      | .Ok (.Send m) => some ({ word := .octets (bytes m.val), mark := mark (some id) }, { d with procs := update d.procs p (some (.making s false (some id) (age + 1))) })
      | .Ok (.Done x m) => after (committee.Share.write x) fun w => after (committee.Share.read (slice (bytes w.val))) <| Option.map fun x =>
          ({ word := .octets (bytes m.val), mark := mark (some id), stored := some (keyOf T id x), «name» := bytes x.public.name.val },
            { d with shares := d.shares ++ [(keyOf T id x, x)], procs := update d.procs p (some (.making s true (some id) (age + 1))) })
      | .Err _ => ends
  | .making .., _ => some ({}, d)
  | .using e, y => (MoulinSealedBound.feeds { T.setting pk with level := (formOf (T.wire (G := G))).level } X (((keyIn e.t).toList.map (i, ·, 0)), 0, 0)
      ⟨d.armed, fun _ => some e⟩ p e y).map fun z => ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map .using) })
/-- One step of the machine, or none if a call does not return. -/
def step : Command (types G Unit) ⊕ Bid → Option (Said G × Bench G)
  | .inl (.sign r) => some ({}, { d with armed := r :: d.armed })
  | .inl _ => some ({}, d)
  | .inr (.open p task period u) => opens T X pk i seed hedge d p task period u
  | .inr (.copy p p') => some ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.feed p y) => (d.procs p).elim (some ({}, d)) fun e => feeds T X pk i d p e y

/-! ## The game -/
/-- The record of commands, answers and corruptions as the goals read it, the seeds and hedges, and the machines. -/
structure World (T : Site) (G : Setup) where
  (log : Log (layered (T.wire (G := G)))) (seed hedge : Party G → Dig) (bench : Party G → Bench G := fun _ => {}) (broke : Bool := false)
variable {T}
def World.move : (x : Call G) → World T G → x.Reply × World T G
  | .ora z, w => (X.ora z, w)
  | .fn f, w => (X.fn f, w)
  | .key j, w => ((X.K.gen (w.seed j)).1, w)
  | .step i run x, w => if Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      match step T X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) x with
      | some y => (some y.1, { w with log := w.log.add (.step i run (x.map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2 })
      | none => (none, { w with broke := true })
    else (none, w)
/-- The state as the goals read it: the record, and the points of each stored share. -/
def World.read (w : World T G) : Config (layered (T.wire (G := G))) :=
  ⟨w.log, fun i => ((0, 0), { named := (w.bench i).shares.map fun x => (bytes x.2.public.name.val, x.1, pointsOf x.2, fun _ => none) }), {}⟩
/-- The goals call H and ExpandA alone. -/
def table : (z : Oracle G) → Oracle.Ans G z | .inl (.inl z) => X.ora z | z => (Oracle.law G z).support_nonempty.some
variable (T)
def play (win : Goal (layered (T.wire (G := G))) α) (A : Adversary G α) : PMF Prop :=
  (unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World T G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke ∨ b
/-- The chance that a call does not return, or that the goal is reached. -/
def chance (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (T.wire (G := G))) α) (A : Adversary G α) : ℝ := upper fun d => play T (tablesOf K r d) win A True

/-! ## The claims -/
/-- Each call passes on to the game on bytes, but for bids that Short refuses. -/
def lift (K : MoulinMajority.Kem) (G : Setup) (α : Type) :
    Common.Layer (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (fun i => (y.2 i).map fun s => (s.2.seed, s.1.1.2), ())
  host
    | .ora z, s => .ask (.inl (.oracle (.inl (.inl z)))) fun y => .ret (y, s)
    | .fn f, s => .ask (.inl (.oracle (.inl (.inr (.inl f))))) fun y => .ret (y, s)
    | .key j, s => .ask (.inl (.ideal none j)) fun y => .ret (y.getD [], s)
    | .step i run x, s => if Short x then .ask (.inl (.step i run x)) fun y => .ret (y.map (·.1), s) else pure (none, s)
  last a _ := pure a
/-- Each committee has the indices 1 to n, the one that runs has 96 free bytes, the KEM has the lengths of ML-KEM-1024 and its keys pass their test, and words have 64 bits. -/
structure Suits (G : Setup) (K : MoulinMajority.Kem) : Prop where
  (laid : Laid G) (context : T.context.length = 96) (sized : Refine.Moulin.Sized K) (valid : ∀ x, K.key (K.gen x).1) (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) (T : Site) K r, Suits T G K →
  (∀ A, chance T K r forged A ≤ reach T K forged ((lift T K G _).run A)) ∧ (∀ A, chance T K r forgedHere A ≤ reach T K forgedHere ((lift T K G _).run A)) ∧
  ∀ A, chance T K r (RealKem.exposed T.wire) A ≤ reach T K (RealKem.exposed T.wire) ((lift T K G _).run A)
/-- The oracles of the game on bytes at these tables and the spare tables e and e'. -/
def spared (X : Tables) (e : (x : Sealed.OnBytes.Point G) → x.Ans) (e' : (x : More G) → x.Ans) : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl (.inl z) => X.ora z | .inl (.inr (.inl f)) => X.fn f | .inl (.inr (.inr x)) => e x | .inr x => e' x
/-- At all tables, spare tables, seeds, hedges and spare keys, and for each set S: the chance that a call does not return, or that the attacker's output and the record of all words lie in S, is at
most the chance on bytes that they lie in S or that an honest machine makes one ciphertext with two secrets. So where that event has no chance, each call returns and the two laws are one. -/
def Says : Prop := ∀ (G : Setup) (α : Type) (T : Site) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α) (S : Set (α × Log (layered (T.wire (G := G))))),
  Suits T G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes T X.K G).State := (((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk })
  (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World T G)).toOuterMeasure {r | r.2.broke ∨ (r.1, r.2.log) ∈ S} ≤
    (fixed (spared X e e') (((lift T X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | (r.1, (RealKem.plain (asRead r.2)).log) ∈ S ∨ RealKem.Twice X.K T.wire (asRead r.2)}
/-- With at most e honest signers that fork in each session of all keys, where f + e is below the threshold, a forgery or a right secret on the code within the caps
costs no more than the win on bytes, which is one within the budget and the caps, or one ciphertext with two secrets. -/
def Borne : Prop := ∀ (G : Setup) (T : Site) K r (e : ℕ → ℕ), Suits T G K → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, chance T K r (fun (f : Claim) g => do
    pure ((← (layered T.wire).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      reach T K forgedHere ((lift T K G _).run A)) ∧
  ∀ A, chance T K r (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)) A ≤ reach T K (RealKem.exposed T.wire) ((lift T K G _).run A)
/-- At most M steps and reads of the directory together, of which at most S ask to start a key generation, refused ones included. -/
def Paced (A : Adversary G α) (M S : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls Call.makes (A i) S
/-- The layer answers a call of an oracle by at most one call below, makes none of its own, and keeps the counts of calls, of steps with the reads of the directory, and of starts. -/
def Lifts : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type), (lift T K G α).Profile Call.isOra Threshold.Move.isOracle id ∧ ∀ n M S A,
  ((∀ i, Law.Calls Call.isOra (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((lift T K G α).run A i) n) ∧
  (Paced A M S → Making.Paced ((lift T K G α).run A) M S ∧ (lift T K G α).Own Call.isOra (onBelow Threshold.Move.isOracle) A 0)
/-- Forgery on the code under the key's own approvals, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire forgedHere m S B + 1 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  Near (chance T K r forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K T.wire).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K T.wire forgedHere m S B + 1 / 2 ^ 1900)
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r (RealKem.exposed T.wire) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K T.wire (RealKem.exposed T.wire) m S B + 1 / 2 ^ 1900
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  Near (chance T K r (RealKem.exposed T.wire) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K T.wire).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K T.wire (RealKem.exposed T.wire) m S B + 1 / 2 ^ 1900)
end Refine.MoulinSealedBound.Keys
