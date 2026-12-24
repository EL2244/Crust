import Refine.MoulinSealedBound.Statement
import MoulinMajority.Sealed.OnBytes.Chosen.Statement
/-! # The sealed game on the code, with key generation on keys that corrupt members choose

The game of `MoulinSealedBound/Keys/Statement`, where the attacker gives the bytes of the committee at each start of a key generation, after it has read the keys of honest machines and called the oracles.
The keys of corrupt members and the 96 free bytes are its own, anew at each start, and two honest members may get different bytes. The code reads these bytes, and refuses another form, equal keys and a
partner's key that fails the test of the KEM. A share keeps its committee, and a store also shows the hash of that committee. Corrupt machines still get a seed, which no step reads.

*The caller* keeps the duties of that file, and one more, which stands for the approval of a description by the operators. It passes only bytes that hold the threshold and the size of the committee and, at the
place of each honest member, that member's true key. No party can make this test, and the code, which finds its own place by its key, answers a start on other bytes (`WitnessMore`). A caller meets it by a channel
that proves each member as the sender of its key. By reading, a machine that starts beside keys of the attacker alone stores a key that the attacker knows, so one lapse loses that key. Batches start with no approval.

*Descriptions.* Many descriptions and key generations may share one set of honest keys, also after a share was stored, which the specification refuses, and they count against the cap on identifiers. All share
the keys, hedges and places of the honest members, so the new honest keys of a retry or of a second signing key lie in another instance of the game, and no claim joins instances. Places are fixed before keys, so a
committee ordered by its keys is outside. The goals name a sharing by its public part, so no claim says on which description a key was made.

*The KEM* has the lengths of ML-KEM-1024 under each key that passes its test, its calls are taken to return on each string and to refuse exactly where the test fails, and so a panic of ML-KEM on a chosen
key is outside. The relay, the reduction and the solvers run the test and encapsulation on strings of the attacker at no counted cost, so the terms are read for a KEM that is cheap on all strings and shows no honest secret there. No copy of a live honest key is in play: inside the committee the code refuses it, and a machine outside never runs. The other limits, terms and figures are those of
`MoulinSealedBound/Keys/Statement` and `OnBytes/Chosen/Game`, but for those on chosen keys, on one description and on runs beside a corrupt member. Starts are not capped below 2^59 steps, and by hand, among 256 machines at a failure rate of 2^-175 and the least spread 2^-256, the statistical
terms of the classical bounds alone are about 2^-99 at a start in each step, or 2^-110 at 2^31 starts. The two advantages in IND-CCA2 are larger, and at a spread of 2^-175 repeats alone pass 2^-27 among 128 members at 2^58 steps. `Chosen/Algorithm` names the circuits in the quantum bounds, and `Chosen/Witness` has a run
that stores beside a chosen key. No run within the premises of the bounds is shown to store a share, and the goal on secrets is not shown won. -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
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
/-- The strings of a bid have less than 2^60 bytes. -/
def Brief : Command (types G Unit) ⊕ Bid → Prop
  | .inr (.open _ task _ _ about) => task.length < 2 ^ 60 ∧ about.length < 2 ^ 60
  | .inr (.feed p y) => Short (G := G) (V := Unit) (.inr (.feed p y))
  | _ => True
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
/-- The bytes y hold the threshold and the size of the committee, and the true key of each honest member. -/
def Approved (y : Bytes) : Prop := y.take 2 = (T.header G).take 2 ∧ ∀ j ∈ G.members T.home \ G.corrupt, keyAt y j = pk j
/-- The first call. If Committee::read refuses bytes that the game on bytes takes, or the code starts on a task that this game does not read, or sends a first message of another length
than a nonce and, in key generation, a ciphertext for each other member, the attacker wins. -/
def opens (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (u : Dig) (about : Bytes) : Option (Said G × Bench G) := letI := X.ext
  let refused := some (({} : Said G), d); let shape := (decodeParts task).bind (T.shape (G := G))
  if d.procs p ≠ none ∨ i ∉ G.members T.home then refused else after (sealed.Source.new (arr _ u) (arr _ hedge) ⟨BitVec.ofFin period⟩) fun source =>
    if part task 1 = [1] then if ¬ Approved T pk about then refused else after (committee.Committee.read (slice about)) fun
      | none => if T.Takes pk X.K i about then none else refused
      | some c => after (sealed.party.KeyGen.start c (arr _ seed) (slice task) source) fun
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
/-- The hash of the committee of a share. -/
def cohortOf (s : committee.Share) : Bytes := List.ofFn (X.hashOf "cohort" [bytes s.public.committee.bytes.val])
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
          ({ word := .octets (bytes m.val), mark := mark (some id), stored := some (keyOf T id x), «name» := bytes x.public.name.val, cohort := cohortOf X x },
            { d with shares := d.shares ++ [(keyOf T id x, x)], procs := update d.procs p (some (.making s true (some id) (age + 1))) })
      | .Err _ => ends
  | .making .., _ => some ({}, d)
  | .using e, y => (MoulinSealedBound.feeds { T.setting pk with level := (formOf (T.wire (G := G) X.K)).level } X (((keyIn e.t).toList.map (i, ·, 0)), 0, 0)
      ⟨d.armed, fun _ => some e⟩ p e y).map fun z => ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map .using) })
/-- One step of the machine, or none if a call does not return. -/
def step : Command (types G Unit) ⊕ Bid → Option (Said G × Bench G)
  | .inl (.sign r) => some ({}, { d with armed := r :: d.armed })
  | .inl _ => some ({}, d)
  | .inr (.open p task period u about) => opens T X pk i seed hedge d p task period u about
  | .inr (.copy p p') => some ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.feed p y) => (d.procs p).elim (some ({}, d)) fun e => feeds T X pk i d p e y

/-! ## The game -/
/-- The record of commands, answers and corruptions as the goals read it, the seeds and hedges, and the machines. -/
structure World (T : Site) (K : MoulinMajority.Kem) (G : Setup) where
  (log : Log (layered (T.wire (G := G) K))) (seed hedge : Party G → Dig) (bench : Party G → Bench G := fun _ => {}) (broke : Bool := false)
variable {T} {K : MoulinMajority.Kem}
def World.move : (x : Call G) → World T K G → x.Reply × World T K G
  | .ora z, w => (X.ora z, w)
  | .fn f, w => (X.fn f, w)
  | .key j, w => ((X.K.gen (w.seed j)).1, w)
  | .step i run x, w => if Brief x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      match step T X (fun j => (X.K.gen (w.seed j)).1) i (w.seed i) (w.hedge i) (w.bench i) x with
      | some y => (some y.1, { w with log := w.log.add (.step i run (x.map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2 })
      | none => (none, { w with broke := true })
    else (none, w)
/-- The state as the goals read it: the record, and the points of each stored share. -/
def World.read (w : World T K G) : Config (layered (T.wire (G := G) K)) :=
  ⟨w.log, fun i => ((0, 0), { named := (w.bench i).shares.map fun x => (bytes x.2.public.name.val, x.1, pointsOf x.2, fun _ => none) }), {}⟩
/-- The goals call H and ExpandA alone. -/
def table : (z : Oracle G) → Oracle.Ans G z | .inl (.inl z) => X.ora z | z => (Oracle.law G z).support_nonempty.some
variable (T)
def play (win : Goal (layered (T.wire (G := G) K)) α) (A : Adversary G α) : PMF Prop :=
  (unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).bind fun seed =>
    (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World T K G)).bind fun e =>
    (fixed (table X) (win e.1 e.2.read)).map fun b => e.2.broke ∨ b
/-- The chance that a call does not return, or that the goal is reached. -/
def chance (K : MoulinMajority.Kem) (r : Rest) (win : Goal (layered (T.wire (G := G) K)) α) (A : Adversary G α) : ℝ := upper fun d => play T (tablesOf K r d) win A True

/-! ## The claims -/
/-- Each call passes on to the game on bytes, but for bids that Brief refuses. -/
def lift (K : MoulinMajority.Kem) (G : Setup) (α : Type) :
    Common.Layer (Party G → Option (Dig × Dig)) (Call.Reply (G := G)) α (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (fun i => (y.2 i).map fun s => (s.1.2.seed, s.1.1.1.2), ())
  host
    | .ora z, s => .ask (.inl (.oracle (.inl (.inl z)))) fun y => .ret (y, s)
    | .fn f, s => .ask (.inl (.oracle (.inl (.inr (.inl f))))) fun y => .ret (y, s)
    | .key j, s => .ask (.inl (.ideal none j)) fun y => .ret (y.getD [], s)
    | .step i run x, s => if Brief x then .ask (.inl (.step i run x)) fun y => .ret (y.map (·.1), s) else pure (none, s)
  last a _ := pure a
/-- Each committee has the indices 1 to n, the KEM has the lengths of ML-KEM-1024 and its keys pass their test, and words have 64 bits. -/
structure Suits (_ : Site) (G : Setup) (K : MoulinMajority.Kem) : Prop where
  (laid : Laid G) (sized : Refine.Moulin.Sized K) (valid : ∀ x, K.key (K.gen x).1) (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) (T : Site) K r, Suits T G K →
  (∀ A, chance T K r forged A ≤ reach T K forged ((lift T K G _).run A)) ∧ (∀ A, chance T K r forgedHere A ≤ reach T K forgedHere ((lift T K G _).run A)) ∧
  ∀ A, chance T K r (RealKem.exposed (T.wire K)) A ≤ reach T K (RealKem.exposed (T.wire K)) ((lift T K G _).run A)
/-- The oracles of the game on bytes at these tables and the spare tables e and e'. -/
def spared (X : Tables) (e : (x : Sealed.OnBytes.Point G) → x.Ans) (e' : (x : More G) → x.Ans) : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl (.inl z) => X.ora z | .inl (.inr (.inl f)) => X.fn f | .inl (.inr (.inr x)) => e x | .inr x => e' x
/-- At all tables, spare tables, seeds, hedges and spare keys, and for each set S: the chance that a call does not return, or that the attacker's output and the record of all words lie in S, is at
most the chance on bytes that they lie in S or that an honest machine makes one ciphertext to an honest member with two secrets. So where that event has no chance, each call returns and the two laws are one. -/
def Says : Prop := ∀ (G : Setup) (α : Type) (T : Site) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α) (S : Set (α × Log (layered (T.wire (G := G) X.K)))),
  Suits T G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes T X.K G).State := ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk }), [])
  (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World T X.K G)).toOuterMeasure {r | r.2.broke ∨ (r.1, r.2.log) ∈ S} ≤
    (fixed (spared X e e') (((lift T X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes T X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | (r.1, (RealKem.plain (asRead r.2)).log) ∈ S ∨ RealKem.Twice X.K (T.wire X.K) (asRead r.2)}
/-- With at most e honest signers that fork in each session of all keys, where f + e is below the threshold, a forgery or a right secret on the code within the caps
costs no more than the win on bytes, which is one within the budget and the caps, or one ciphertext to an honest member with two secrets. -/
def Borne : Prop := ∀ (G : Setup) (T : Site) K r (e : ℕ → ℕ), Suits T G K → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, chance T K r (fun (f : Claim) g => do
    pure ((← (layered (T.wire K)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      reach T K forgedHere ((lift T K G _).run A)) ∧
  ∀ A, chance T K r (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)) A ≤ reach T K (RealKem.exposed (T.wire K)) ((lift T K G _).run A)
/-- At most M steps and reads of the directory together, of which at most S ask to start a key generation, refused ones included. -/
def Paced (A : Adversary G α) (M S : ℕ) : Prop := Sends Call.isOra A M ∧ ∀ i, Law.Calls Call.makes (A i) S
/-- The layer answers a call of an oracle by at most one call below, makes none of its own, and keeps the counts of calls, of steps with the reads of the directory, and of starts. -/
def Lifts : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type), (lift T K G α).Profile Call.isOra Threshold.Move.isOracle id ∧ ∀ n M S A,
  ((∀ i, Law.Calls Call.isOra (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((lift T K G α).run A i) n) ∧
  (Paced A M S → Making.Paced ((lift T K G α).run A) M S ∧ (lift T K G α).Own Call.isOra (onBelow Threshold.Move.isOracle) A 0)
/-- Forgery on the code under the key's own approvals, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K (T.wire K) forgedHere m S B + 1 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  Near (chance T K r forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (RealKem.rootTerm' v G c m)
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (T.wire K) forgedHere m S B + 1 / 2 ^ 1900)
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S pre A, Suits T G K → Fits G (n + 4 * M) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S →
  let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run ((lift T K G _).run A)
  chance T K r (RealKem.exposed (T.wire K)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (T.wire K)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + RealKem.kemTerm K (T.wire K) (RealKem.exposed (T.wire K)) m S B + 1 / 2 ^ 1900
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run A.shadow)
  Near (chance T K r (RealKem.exposed (T.wire K)) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (T.wire K)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (RealKem.rootTerm' v G c m) (RealKem.addedTerm' v G c m + RealKem.kemTerm K (T.wire K) (RealKem.exposed (T.wire K)) m S B + 1 / 2 ^ 1900)
end Refine.MoulinSealedBound.Chosen
