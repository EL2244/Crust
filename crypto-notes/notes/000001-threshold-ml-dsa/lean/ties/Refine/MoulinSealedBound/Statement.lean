import Refine.MoulinMajority.Statement.Game
import Refine.MoulinSealed.Statement.Reads
import MoulinMajority.Sealed.OnBytes.Forks.Statement
/-! # The sealed game on the code

The attacker holds the network, the coordinator and at most (T - 1)/2 parties of each committee, which are corrupt from the start. At honest parties it makes the public
calls of sealed batches and of online phases: it names the task, the period and the seed of each draw, copies any process between two calls, and starts new ones. A call that
does not return is a win. While each session of all keys has an honest signer whose calls lie on one line, a forgery or a found secret costs what it costs in the game on bytes.
One session that breaks this, also by an End at restored copies, voids the bounds for all keys. No claim bounds the chance of such a break with sound seeds and no copies.

*Oracles.* They are drawn whole. Bytes of the tables that no game draws are free, but for the streams of SHAKE128, which are made to hold 256 values in 1,344 bytes. At the label
of the tie weights the attacker reads the weights and the rest of the stream by two calls, so n is up to twice the count of real calls. Hashes, streams and secrets of the code are hand-written models, and each
stream of ExpandA is full, with no term. The set-up and the maps `level` and `name` are free code inside the solvers.

*Set-up.* It is that of the game on bytes: classical, over ideal channels, ended before the first call, with no batch. One committee keeps shares. It may keep
many keys here, where the specification allows one stored share for a description, so the specified case is one key, and many keys need many committees, which
this game does not play. The bytes of the committee and the names of
sharings are fixed before the oracles are drawn, where a real name is a value of Hash. Each pair has one uniform key for all sharings, where the code stores a set with each share.
Each machine has one uniform hedge. A party reads its share from the bytes of a stored share.

*The caller.* It makes the calls named here and no other on the share, its pair keys or the hedge: so no unsealed batch, no spend and no key file, which the crate asks for to retire
an old committee. It finds the share by the name in the task. It opens a phase only on a request that its application approved with the key, the signers, the message and the
attempts, where the crate asks for the message and the sharing alone, so the levels above 1 rest on the caller. The approvals of the specification never name the attempts. The step to the caller of the specification holds by hand: one approval
in this game at the first request for each list of attempts, at most twice the steps, so 2^58 steps. The caller drops a batch that has failed or sent its last
message, and a phase that has failed or ended. It shows all aborts but complaints, and an empty last message, as silence and refuses strings of 2^60 bytes or
more. A phase reads the
batch that opened it, a failed phase leaves the batch in use, and no session expires.

*Outside.* The module host, which is not translated and is not this caller, runs that make or move keys, the terms for ML-KEM, the coordinator's code and strong forgery. The listed ML-KEM keys serve as names in the draw alone, so the KEM carries
nothing here. If the code starts on a task that the game on bytes does not read, or its first message has not 64 bytes, the attacker wins. The limits of `OnBytes/Game`, `Statement`, `Claims` and `SecretClaims` hold
here too: at most 2^59 steps and 2^23 keys, H cut at 256 bytes, a verifier on decoded signatures with no step to bytes, a forger that sees all of t, no count of the work of the relay
and the reduction (about 2^150 blocks at 2^128 calls on the code, and 2^151.3 on the spare table of the game on bytes in a circuit, by hand), and quantum bounds
that the terms for collisions alone empty from about 2^168 calls. In full
depth a search among challenges voids the sum over 2^23 keys from about 2^98 calls, by hand. The key-only term leads at 2^23 keys.
By the linear rule for lattice attacks, a heuristic that counts gates, it is about 2^-35 at 2^128 classical calls and 2^-20 in depth 2^40 gates (2^-18 at four
calls for each call), void from about 2^140 and 2^125 calls at the work of the relay. These figures take indexed tables and one pass over each stream, a form
that is not written. As written the relay alone takes over 2^47 steps for a call on a stream of a pair, which at one gate a step voids the sum over 2^23 keys
from about 2^133 such classical calls and 2^120 in superposition (2^110 and 2^92 at the core-SVP estimates, or 2^133 and 2^115 for one key). The reduction as written
takes over 2^176 steps at 2^59 steps, by hand, which voids this sum from about 2^53 steps at the core-SVP estimate of 181.0 bits and from about 2^47 at 164.3 bits with a
quantum sieve. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and the term of one key from about 2^48
(2^7 and 2^30 at the quantum price, for calls in superposition), with private oracles free. Read as written, the tables of these oracles void the sum from about 2^79
classical calls and the term of one key
from about 2^91, with no step. So 2^-133 for each key is one term of a bound, and no margin of the code.
-/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {V α : Type} (N : Setting G V)

/-- Calls of the oracles, and a command or a bid at machine i. -/
inductive Call (G : Setup) (V : Type) | ora (z : Ora) | fn (f : Fun) | step (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Bid)
abbrev Call.Reply : Call G V → Type | .ora z => z.Ans | .fn f => f.Ans | .step .. => Option (Said G)
def Call.isOra : Call G V → Bool | .step .. => false | _ => true
/-- The attacker gets the public value of the set-up and the stores of corrupt machines. -/
abbrev Adversary (G : Setup) (V α : Type) := (types G V).Pub × (Party G → Option (Store G)) → Prog (Call G V) Call.Reply α
/-- The strings of a bid have less than 2^60 bytes. -/
def Short : Command (types G V) ⊕ Bid → Prop
  | .inr (.open _ y ..) | .inr (.feed _ (.reply y)) | .inr (.feed _ (.handed y)) | .inr (.feed _ (.sign _ y)) | .inr (.feed _ (.online _ y)) => y.length < 2 ^ 60
  | _ => True

/-! ## A machine -/
/-- A batch that runs, a ready batch with its phases, of which those that have ended hold nothing, or a batch that is gone. -/
inductive Stands | batch (s : sealed.party.Prepare prepare.Either) | ready (b : sign.Batch) (phases : ℕ → Option (Option sign.Signing)) | dropped
/-- A process: its task, its identifier once the first reply has passed, the count of its calls under it, and the state of the code. -/
structure Seat (G : Setup) where (t : MoulinMajority.Task G) (rid : Option Dig) (age : ℕ) (stands : Stands)
structure Bench (G : Setup) (V : Type) where (armed : List (Request (types G V)) := []) (procs : ℕ → Option (Seat G) := fun _ => none)
/-- A complaint names a party of the committee by its index. -/
def heard : Abort → Word G
  | .Complaint b => ((G.members N.home).filter (G.point · = b.val)).min.elim .nothing .complaint
  | _ => .nothing
def lastly (m : alloc.vec.Vec U8) : Word G := if m.val = [] then .nothing else .octets (bytes m.val)
/-- The value of a call, if it returns. -/
def after {β γ : Type} (r : Result β) (f : β → Option γ) : Option γ := if h : ∃ x, r = .ok x then f h.choose else none
variable (X : Tables) (i : Party G) (store : Store G) (d : Bench G V)
/-- The stored form of the share v of the key: its name, the key, the points and a pair key for each index. -/
def record (key : KeyInfo) (v : Vals) : Refine.Moulin.Stored :=
  { view := N.name key, rho := key.rho, T := key.t, share := v, keys := fun p => if p = G.point i then List.replicate 64 0 else
      ((G.members N.home).filter (G.point · = p)).min.elim (List.replicate 64 0) fun j => List.ofFn (store.2.1 j) }
/-- The first call. -/
def opens (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) : Option (Said G × Bench G V) := letI := X.ext
  let pub := store.1.map (·.2.1); let refused := some ((Word.nothing, none), d)
  match d.procs p, (pub.find? (N.name · = part task 5)).bind fun key => store.1.find? fun y => y.1 = i ∧ y.2.1 = key with
  | none, some (_, key, v) => after (committee.Share.read (slice (storedBytes X N.committee i (record N i store key v)))) fun
    | none => none
    | some share => after (sealed.Source.new (arr _ seed) (arr _ store.2.2) ⟨BitVec.ofFin period⟩) fun source =>
      after (sealed.party.PrepareEither.start share (slice task) source) fun
        | .Ok (s, m) => if m.val.length ≠ 64 then none else ((decodeParts task).bind (N.task pub)).map fun t =>
            ((.nonce (block 64 (bytes m.val) 0), none), { d with procs := update d.procs p (some ⟨t, none, 0, .batch s⟩) })
        | .Err _ => refused
  | _, _ => refused
/-- A later call on process p, which stands at e. -/
def feeds (p : ℕ) (e : Seat G) (y : Feed) : Option (Said G × Bench G V) := letI := X.ext
  let I := prepare.Either.Insts.Moulin_majorityPrepareProgram; let refused := some ((Word.nothing, none), d)
  let goes (w : Word G) (rid : Option Dig) (s : Stands) := some ((w, rid.map (e.t, ·, e.age)),
    { d with procs := update d.procs p (some ⟨e.t, rid, if rid.isSome then e.age + 1 else 0, s⟩) })
  match e.stands, y with
  | .batch s, .reply y => after (sealed.party.Prepare.round I s (slice y)) fun (r, s) =>
    let rid := some (Refine.MoulinSealed.digest s.inner.early.ch.session)
    match r with
    | .Ok (.Send m) => goes (.octets (bytes m.val)) rid (.batch s)
    | .Ok (.Done b m) => goes (lastly m) rid (b.elim .dropped (.ready · fun _ => none))
    | .Err a => goes (heard N a) e.rid .dropped
  | .batch s, .handed y => after (sealed.party.Prepare.handed I s (slice y)) fun a => goes (heard N a) e.rid .dropped
  | .batch s, .stop => after (sealed.party.Prepare.disclose I s) fun m => goes (m.elim .nothing fun m => .octets (bytes m.val)) e.rid .dropped
  | .ready b phases, .sign k y => match e.t.afterCommit with
    | .batch S key _ =>
      if phases k = none ∧ ⟨holding G V N.level (store.1.map (·.2.1)) key, S, part y 2, .attempts ((part y 1).tail.map (·.val))⟩ ∈ d.armed then
        after (sign.Batch.sign b (slice y) (slice (part y 2))) fun
          | (.Ok (s, m), b) => goes (.octets (bytes m.val)) e.rid (.ready b (update phases k (some (some s))))
          | (.Err _, b) => some ((.nothing, none), { d with procs := update d.procs p (some { e with stands := .ready b phases }) })
      else refused
    | _ => refused
  | .ready b phases, .online k y => (phases k).join.elim refused fun s => after (sign.Signing.round s b (slice y)) fun
    | (.Ok (.Send m), s) => goes (.octets (bytes m.val)) e.rid (.ready b (update phases k (some (some s))))
    | (.Ok (.Done _ m), _) => goes (lastly m) e.rid (.ready b (update phases k (some none)))
    | (.Err a, _) => goes (heard N a) e.rid (.ready b (update phases k (some none)))
  | _, _ => refused
/-- One step of the machine, or none if a call does not return. -/
def step : Command (types G V) ⊕ Bid → Option (Said G × Bench G V)
  | .inl (.sign r) => some ((.nothing, none), { d with armed := r :: d.armed })
  | .inl _ => some ((.nothing, none), d)
  | .inr (.open p task period seed) => opens N X i store d p task period seed
  | .inr (.copy p p') => some ((.nothing, none), if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.feed p y) => (d.procs p).elim (some ((.nothing, none), d)) fun e => feeds N X store d p e y

/-! ## The game -/
/-- The record of commands, answers and corruptions as the goals of the game on bytes read it, the stores, and the machines. -/
structure World (N : Setting G V) where
  (log : Log (layered N.form)) (store : Party G → Store G) (bench : Party G → Bench G V := fun _ => {}) (broke : Bool := false)
variable {N}
def World.move : (x : Call G V) → World N → x.Reply × World N
  | .ora z, w => (X.ora z, w)
  | .fn f, w => (X.fn f, w)
  | .step i run x, w => if Short x ∧ ¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t) then
      match step N X i (w.store i) (w.bench i) x with
      | some y => (some y.1, { w with log := w.log.add (.step i run (x.map id fun _ => .copy 0 0) y.1 []), bench := update w.bench i y.2 })
      | none => (none, { w with broke := true })
    else (none, w)
variable (N)
/-- The oracles of the game on bytes at these tables. Neither the set-up nor a goal reads the spare table. -/
def table : (z : Octet G) → Octet.Ans G z | .inl z => X.ora z | .inr (.inl f) => X.fn f | .inr (.inr x) => x.law.support_nonempty.some
/-- A call does not return, or the goal is reached and the record meets P. -/
def playWith (P : Log (layered N.form) → Prop) (win : Goal (layered N.form) α) (A : Adversary G V α) : PMF Prop :=
  (fixed (table X) (onBytes N).setup).bind fun y =>
    (lawWith (fun x w => .pure (World.move X x w)) (A (y.1, fun i => if i ∈ G.corrupt then some (y.2.1 i).1 else none))
      ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩).bind fun e =>
    (fixed (table X) ((win e.1 ⟨e.2.log, fun i => (e.2.store i, {}), ()⟩).via N.oracle)).map fun b => e.2.broke ∨ b ∧ P e.2.log
def play (win : Goal (layered N.form) α) (A : Adversary G V α) : PMF Prop := playWith N X Budget win A
def tablesOf (K : Kem) (r : Rest) (d : Refine.Moulin.Drawn) : Tables := ⟨fun f => d (.inr f), fun z => d (.inl z), K, r.hx, r.ux, r.x128, r.more⟩
/-- The chance that a call does not return, or that the goal is reached within the budget. -/
def chance (K : Kem) (r : Rest) (win : Goal (layered N.form) α) (A : Adversary G V α) : ℝ := upper fun d => play N (tablesOf K r d) win A True
/-- The same with at most e forked honest signers in each session in the place of the budget. -/
def chanceForked (K : Kem) (r : Rest) (e : ℕ → ℕ) (win : Goal (layered N.form) α) (A : Adversary G V α) : ℝ :=
  upper fun d => playWith N (tablesOf K r d) (Forked N.form · e) win A True

/-! ## The claims -/
/-- Each call passes on to the game on bytes, but for bids that Short refuses. -/
def lift (α : Type) : Common.Layer ((types G V).Pub × (Party G → Option (Store G))) (Call.Reply (G := G) (V := V)) α (Start N.form) (Threshold.Move.Reply (S := onBytes N)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure ((y.1, fun i => (y.2 i).map (·.1)), ())
  host
    | .ora z, s => .ask (.inl (.oracle (.inl z))) fun y => .ret (y, s)
    | .fn f, s => .ask (.inl (.oracle (.inr (.inl f)))) fun y => .ret (y, s)
    | .step i run x, s => if Short x then .ask (.inl (.step i run x)) fun y => .ret (y.map (·.1), s) else pure (none, s)
  last a _ := pure a
/-- The attacker as one of the game on bytes. -/
def lifted (A : Adversary G V α) : Threshold.Adversary (onBytes N) α := (lift N α).run A
/-- At most (T - 1)/2 parties of each committee are corrupt. Each committee has the indices 1 to n, the one that keeps shares has bytes of the crate's form,
names have 64 bytes, and words have 64 bits. Bytes of this form list no key twice. -/
structure Suits : Prop where
  (laid : Laid G) (formed : Formed (G.threshold N.home) #(G.members N.home) N.committee) (named : ∀ key, (N.name key).length = 64)
  (wide : System.Platform.numBits = 64)
/-- What is won on the code is won on bytes. -/
def Transfer : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r, Suits N → Refine.Moulin.Sized K →
  (∀ level A, chance N K r ((model N.form).unapproved level) A ≤ forgeryOnBytes N level (lifted N A)) ∧
  ∀ A, chance N K r found A ≤ exposureOnBytes N (lifted N A)
/-- Where f + e is below the threshold of each committee, a win on the code with at most e forked signers in each session costs no more than a win on bytes within the budget. -/
def Borne : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r (e : ℕ → ℕ), Suits N → Refine.Moulin.Sized K →
  (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ level A, chanceForked N K r e ((model N.form).unapproved level) A ≤ forgeryOnBytes N level (lifted N A)) ∧
  ∀ A, chanceForked N K r e found A ≤ exposureOnBytes N (lifted N A)
/-- The same tables, with the spare table e. -/
def spared (e : (x : Point G) → x.Ans) : (z : Octet G) → Octet.Ans G z | .inl z => X.ora z | .inr (.inl f) => X.fn f | .inr (.inr x) => e x
/-- At each table and each spare table, after each set-up, each call returns, and the attacker's output and the record of all words have the law that they have on bytes. -/
def Says : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) (X : Tables) e (A : Adversary G V α), Suits N → Refine.Moulin.Sized X.K →
  ∀ y ∈ (fixed (table X) (onBytes N).setup).support,
  (lawWith (fun x w => .pure (World.move X x w)) (A (y.1, fun i => if i ∈ G.corrupt then some (y.2.1 i).1 else none))
      (⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, fun i => (y.2.1 i).1, fun _ => {}, false⟩ : World N)).map (fun r => (r.1, r.2.log, r.2.broke)) =
    (fixed (spared X e) ((lifted N A (y.1, fun i => if i ∈ G.corrupt then some (y.2.1 i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes N)).answer ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, ()⟩)).map fun r => (r.1, (asRead r.2).log, false)
/-- Forgery on the code, against a classical attacker with n calls and M steps. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M (level : Fin 5) A, Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chance N K r ((model N.form).unapproved level) A ≤
    loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run (lifted N A)))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M pre A, Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chance N K r found A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A))) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000
/-- Forgery on the code, against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))), Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chance N K r ((model N.form).unapproved level) A.shadow)
    (loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run (lifted N A.shadow)))) +
      v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * L) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- Keys and shares on the code, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n d h M pre
  (A : Quantum.Attacker _ (Call G V) Call.Reply Guess), Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chance N K r found A.shadow) (loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A.shadow))) pre κ +
    v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
end Refine.MoulinSealedBound
