import Common.Threshold
import MoulinHelped.Model.KeyOnly
/-! # Helped Moulin as a scheme of the common threshold game

This file writes helped Moulin as a scheme of Common.Threshold, under static corruption of at most f parties of each
committee, where f < T is a parameter of the committee. Read Model/Task, Model/Game and Model/KeyOnly first. A party
keeps its public record of each run: the task, the replies so far and the place of the run. One ideal resource holds
the rest, which is the state of the game of Model/Game: the pairwise random streams of each session, the log of
authentication tags, the exact draws of dithers and wide masks, the caps on runs, and the secret memory of the honest
parties, on which it runs their steps. A corrupt caller reads the log of tags and the public parts of stored keys. It
needs no more, since the adversary names the streams that it shares with honest parties in its replies.

A request to sign names the key with its committee, the T signers that the batch named, the message, the session of
the batch, the attempts and the kind of session. The other parties of a batch help and approve nothing. Levels count
at approval: a message is signed at level 4 once each honest signer of one such request has approved it. An approval
that names the key and the message alone, which is the specification's default, gives level 1. Nothing is claimed for
the count at release, which Bellare, Tessaro and Zhu use, and the scheme notes no release.

The limits of this form are these.
* The committees are a list fixed before the game. They share no party, and each of them is within the bound on
corruption. So the model's own test of a committee only removes wins, a party ignores a consent to move a key to an
unlisted committee, though the log keeps it, and a refresh inside one committee is refused.
* The resource holds all secrets and reads the corrupt set of the setup. So the scheme has its meaning for that set
alone, and no form with adaptive corruption, leaks, restored backups or repeated coins applies. This is the form
without the sealed layer.
* The resource keeps the caps on keys, batches, resharings and attempts at the least honest party, which no real party
does. This departs from the third rule of Common.Threshold, and the claims end at the caps.
* Each committee has an honest majority: 2 f + 1 ≤ N and f < T, so T = N with f = T - 1 is outside. At f = T - 1 one
honest approval excuses a message.
* A party ignores commands for committees outside the list. Approvals in an old committee still excuse a message after
a resharing, and an approval counts when it is given, also if the party cannot act on it. The cap on runs is one for
the whole game.
* Moves are read as values of any length and compared whole. Real moves are finite, and the header of the family's
Statement says what the reductions draw.
* The runs of Threshold/Converse use the matrix 0 and a constant hash, so nothing here bounds from below the chance
that a key is made.
* The bound is that of the family's Statement at 5 (M + 2) moves: 2^-329 + 2^-169 for each run that the setup's cap
allows (no premise bounds this cap), a term for two messages with one μ, and for each key generation that the cap
allows 2^-133 plus 1.07 times the power 511/512 of key-only forgery with all of t shown and of a term for fixed points
of H. At an advantage of 2^-128, which a search among challenges passes from 2^98.3 calls on, this is 2^-127.6 for one key and 2^-104.6 for 2^23. The forger is that of the family's
Statement; Model/LightSimulator has one with the same distribution that draws for a session's parties, and at an abort for each other party of the game, with no cap on parties. The cap
of 2^64 attempts spans all keys, and the term for SampleInBall's cut (ShortChallenge) is not carried over. The bound
says nothing from about 2^256 classical calls on. Its quantum form has its meaning beside ForgerIsAlgorithm and
Counted in Threshold/Claims, and says nothing from about 2^170 calls on, if these are classical or in full depth. The terms of the keys pass 1 sooner in the classical form, and in the quantum form at full depth (the family's Statement).
* The coordinator is the adversary. No party of this scheme coordinates or notes a signature. Threshold/Relay adds an
honest coordinator, and Threshold/Signs has a course that ends in a signature at chosen oracles. Live/Reach shows
Model.Reaches for six and four rounds among honest parties, for some committees and under one unproved premise. No control loses for want of a rule. The claims to
read are in Threshold/Claims; those at the end of this file are their forms over this folder's own game of key-only
forgery with t shown. -/
open Common.Threshold MoulinMajority MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- The rest of a command: the task of a key generation, batch or resharing, the session of a batch with the attempts to
spend and the kind of signing session, or the same for a helper, with the message. -/
inductive Aux (G : Setup)
  | task (t : Task G) | attempts (sid : SessionId G) (ts : List ℕ) (short : Bool) | assist (sid : SessionId G) (ts : List ℕ) (m : Bytes)
/-- Parties are listed by their numbers. A key is the seed rho and t1, and a message is the formatted string M'. -/
abbrev types (G : Setup) : Types :=
  { Id := Party G, Card := Party G, Pub := Unit, Key := Shared.Gauss.Key × Vec 6 (Fin 1024), Msg := Bytes, Sig := Sig, Aux := Aux G }
/-- Committee number ρ, with its threshold and its parties. -/
def committee (G : Setup) (ρ : ℕ) : Committee (types G) := ⟨G.threshold ρ, G.members ρ, ρ⟩
/-- The key of a stored share, with the committee that holds it. -/
def holding (G : Setup) (key : KeyInfo) : Holding (types G) := ⟨(key.rho, high key.t), committee G key.committee⟩
/-- The command that starts a run on a task. -/
def commandOf (t : Task G) : Command (types G) := match t with
  | .keygen ρ => .keygen (committee G ρ) (.task t)
  | .batch .. => .other (.task t)
  | .reshare _ key ρ => .reshare (holding G key) (committee G ρ) (.task t)

/-- What a party asks the resource to do in one of its runs, named by its place. -/
inductive Act (G : Setup)
  | start (t : Task G) | reply (c : ℕ) (r : Broadcast G) (p : Private G) | stop (c : ℕ)
  | next (c : ℕ) (r : Broadcast G) (p : Private G) | sign (c : ℕ) (ts : List ℕ) (m : Bytes)
  | brief (c : ℕ) (ts : List ℕ) (m : Bytes) (x : Vals) | onward (c : ℕ) (r : Broadcast G) (x : Vals)
/-- Programs that make moves of the game over ideal channels. -/
abbrev Moves (G : Setup) := Prog (Move G) Move.Reply
/-- The same, as a move of the game of Model/Game. -/
def Act.move (i : Party G) : Act G → Moves G (Response G)
  | start t => call (Move.start i t)
  | reply c r p => call (Move.reply c r p)
  | stop c => call (Move.abort c)
  | next c r p => call (Move.online (.next c r p))
  | sign c ts m => call (Move.online (.sign c ts m))
  | brief c ts m x => call (Move.online (.fastSign c ts m x))
  | onward c r x => call (Move.online (.fastNext c r x))
/-- What each caller may read: the tags before and after the commit point, the count of runs, the last step of each run
after the commit point, and the public part of each stored share. -/
structure View (G : Setup) where (tags : List (Tag G)) (runs : ℕ) (tags' : List (Tag G)) (steps : List Step) (keys : List (Party G × KeyInfo))
/-- A call to the shared resource: read, or act. -/
inductive Ask (G : Setup) | look | act (x : Act G)
/-- The view, or what the party says. -/
abbrev Ask.Ans : Ask G → Type | look => View G | act _ => Response G
/-- The resource moves a run for an honest caller alone. -/
def Ask.serve (who : Option (Party G)) : (x : Ask G) → Moves G x.Ans
  | look => do let a ← call Move.look; let b ← call (Move.online .look); pure ⟨a.1, a.2, b.1, b.2.1, b.2.2⟩
  | act x => who.elim (pure .quiet) x.move
/-- How the game of Model/Game answers a move. -/
abbrev core : (x : Move G) → GameState G → X (x.Reply × GameState G) := host (mode realHooks fun _ _ _ => pure 0)

/-- A run before the commit point with its place and transcript, a run after it with its place and its transcript at entry
(the flag marks a run that may serve signing requests), an approved short session that waits for the pad with corrupt
signers, a short session, or an ended run. -/
inductive Run (G : Setup)
  | early (c : ℕ) (d : Transcript G) | late (c : ℕ) (d : Transcript G) (batch : Bool)
  | opening (c : ℕ) (d : Transcript G) (ts : List ℕ) (m : Bytes) | short (c : ℕ) | over
/-- A party's runs by the network's labels, newest entry first. -/
abbrev Machine (G : Setup) := List (ℕ × Run G)
/-- A reply of the coordinator, the order to abort and disclose, or the pad with corrupt signers for a round of a short
session. -/
inductive In (G : Setup) | reply (r : Broadcast G) (p : Private G) | stop | pad (x : Vals) | onward (r : Broadcast G) (x : Vals)
/-- The party's message, and the public part of a share that it has just stored. -/
abbrev Out (G : Setup) := Response G × Option KeyInfo
/-- The code of a party for one input: its output, its notes and its next state. -/
abbrev Code (G : Setup) := Prog (Ask G) Ask.Ans ((Out G × List (Note (types G))) × Machine G)
/-- The party sent a message. -/
def sent (y : Response G) : Bool := y matches .sent _
variable (i : Party G) (m : Machine G) (n : ℕ)
/-- The party says nothing and keeps its state. -/
def idle : Code G := pure (((.quiet, none), []), m)
/-- The start of a key generation, batch or resharing. -/
def begin (t : Task G) : Code G := do
  let v ← call Ask.look; let y ← call (Ask.act (.start t))
  pure (((y, none), []), if sent y then (n, .early v.runs ⟨t, []⟩) :: m else m)
/-- The run is a batch of this session that names the signers of the request, on the key of the request. -/
def Serves (r : Request (types G)) (sid : SessionId G) : Run G → Prop
  | .late _ d true => d.sid = some sid ∧ ∃ S key K, d.task = .batch S key K ∧ r.share = holding G key ∧ r.signers = d.task.signers
  | _ => False
/-- The run is a batch of this session that does not name the party as a signer. -/
def Helps (sid : SessionId G) : Run G → Prop | .late _ d true => d.sid = some sid ∧ i ∉ d.task.signers | _ => False
/-- The start of a signing session with all holders. -/
def wave (c : ℕ) (d : Transcript G) (ts : List ℕ) (msg : Bytes) : Code G := do
  let v ← call Ask.look; let y ← call (Ask.act (.sign c ts msg))
  pure (((y, none), []), if sent y then (n, .late v.steps.length d false) :: m else m)
/-- An approved request opens a session with all holders, or waits for the first pad of a short session among the signers
alone. -/
def sign (r : Request (types G)) (sid : SessionId G) (ts : List ℕ) (short : Bool) : Code G :=
  match m.find? fun x => decide (Serves r sid x.2) with
  | some (_, .late c d _) => if short then pure (((.quiet, none), []), (n, .opening c d ts r.msg) :: m) else wave m n c d ts r.msg
  | _ => idle m
/-- A helper joins a session with all holders. It needs no approval. -/
def assist (sid : SessionId G) (ts : List ℕ) (msg : Bytes) : Code G := match m.find? fun x => decide (Helps i sid x.2) with
  | some (_, .late c d _) => wave m n c d ts msg
  | _ => idle m
/-- The first round of a short session. -/
def padded (x : Vals) : Code G := match m.lookup n with
  | some (.opening c _ ts msg) => do
    let v ← call Ask.look; let y ← call (Ask.act (.brief c ts msg x))
    pure (((y, none), []), (n, if sent y then .short v.steps.length else .over) :: m)
  | _ => idle m
/-- A later round of a short session. -/
def onward (r : Broadcast G) (x : Vals) : Code G := match m.lookup n with
  | some (.short c) => do
    let y ← call (Ask.act (.onward c r x)); pure (((y, none), []), m)
  | _ => idle m
/-- A reply. The party notes a key as it stores its share. -/
def hear (r : Broadcast G) (p : Private G) : Code G := match m.lookup n with
  | some (.early c d) => do
    let v ← call Ask.look; let y ← call (Ask.act (.reply c r p)); let v' ← call Ask.look
    let d' : Transcript G := ⟨d.task, r :: d.past⟩
    pure (((y, none), []), (n, if v.steps.length < v'.steps.length then .late v.steps.length d'.afterCommit true
      else if sent y then .early c d' else .over) :: m)
  | some (.late c _ _) => do
    let v ← call Ask.look; let y ← call (Ask.act (.next c r p)); let v' ← call Ask.look
    let key := if v.keys.length < v'.keys.length then v'.keys.head?.map (·.2) else none
    pure (((y, key), key.toList.map fun k => .key (holding G k).key), m)
  | _ => idle m
/-- One step. A reply that names attempts to spend is dropped, since a command alone opens a session. -/
def step : Command (types G) ⊕ In G → Code G
  | .inl c@(.keygen _ (.task t)) | .inl c@(.reshare _ _ (.task t)) | .inl c@(.other (.task t)) =>
    if c = commandOf t then begin m n t else idle m
  | .inl (.sign r@⟨_, _, _, .attempts sid ts short⟩) => if i ∈ r.signers then sign m n r sid ts short else idle m
  | .inl (.other (.assist sid ts msg)) => assist i m n sid ts msg
  | .inr (.pad x) => padded m n x
  | .inr (.onward r x) => if r.request.1 = [] then onward m n r x else idle m
  | .inr (.reply r p) => if r.request.1 = [] then hear m n r p else idle m
  | .inr .stop => match m.lookup n with
    | some (.early c _) => do let y ← call (Ask.act (.stop c)); pure (((y, none), []), (n, .over) :: m)
    | _ => idle m
  | _ => idle m

/-- The scheme. Its verifier is Verify_internal of ML-DSA-65 with at most 55 hints, where SampleInBall reads 256 bytes.
The term for that cut (Model/ShortChallenge, 2^-310 a call) is not carried over to this game. -/
@[reducible] def scheme (G : Setup) : Scheme (types G) Ora Ora.Ans where
  In := In G
  Out := Out G
  State := Machine G
  Shared := GameState G
  Ask := Ask G
  Ans := Ask.Ans
  setup := pure ((), fun _ => [], .init)
  card _ i := i
  coins := .pure ()
  step i n x _ m := (step i m n x).via fun a => call (R := Two Ora.Ans Ask.Ans) (.inr a)
  ideal bad who x z := (x.serve (who.filter fun i => decide (¬ bad i))).serve core z
  verify _ k msg σ := do KeyOnly.accepts (fun y => call (Ora.h y)) 55 ⟨k.1, ← call (Ora.a k.1), k.2⟩ msg σ
/-- Static corruption of at most f parties of each committee, where f < T is a parameter of the committee. -/
def model (G : Setup) : Model (scheme G) := .static fun c => G.f c.label
/-- The chance of a forgery at a level, counted at approval, with H, ExpandA and the hash of the tie weights as random
oracles. -/
def forgery (G : Setup) (level : Fin 5) (A : Threshold.Adversary (scheme G) (Forgery (types G))) : ℝ :=
  (model G).adv (.random Ora.law) G.corrupt ((model G).unapproved level) A

/-- The party stored this share in this run. -/
def Wrote (w : Log (scheme G)) (i : Party G) (run : ℕ) (key : KeyInfo) : Prop := ∃ x y l, .step i run x (y, some key) l ∈ w.events
/-- The share was stored in a key generation of the holding's committee, and has the holding's key. -/
def Origin (w : Log (scheme G)) (h : Holding (types G)) (x : Party G × KeyInfo) : Prop :=
  holding G x.2 = h ∧ ∃ run aux, w.Started x.1 run (.keygen h.com aux) ∧ Wrote w x.1 run x.2
/-- The translation answers each move as the common game does, with the resource's calls sent on as moves. -/
def front : (x : Threshold.Move (scheme G)) → Log (scheme G) × (Party G → Machine G) →
    Moves G (x.Reply × Log (scheme G) × (Party G → Machine G))
  | .oracle z, s => (·, s) <$> call (Move.online (.ora z))
  | .step i run x, s => if ¬ s.1.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.1.Started i run t) then
      (fun y => (some y.1, s.1.add (.step i run x y.1.1 y.1.2), update s.2 i y.2)) <$> (step i (s.2 i) run x).via (Ask.serve (some i))
    else pure (none, s)
  | .corrupt _, s => pure (none, s)
  | .ideal c x, s => if ∀ i ∈ c, s.1.Corrupt i then (some ·, s) <$> x.serve none else pure (none, s)
/-- Moves of the game, as code of a layer with no oracle of its own. -/
def down (p : Moves G α) : Prog (Move G ⊕ Empty) (Two Move.Reply Nothing) α := p.via fun x => call (Sum.inl x)
/-- The translation of an adversary. It forwards each oracle call, makes at most five moves for each other move, and names
the share under which the key was born. -/
def toGame (G : Setup) : Layer (Unit × (Party G → Option (Machine G))) (Threshold.Move.Reply (S := scheme G)) (Forgery (types G))
    Unit (Move.Reply (G := G)) Win where
  σ := Log (scheme G) × (Party G → Machine G)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure (((), fun i => if i ∈ G.corrupt then some [] else none), ⟨(), G.corrupt.toList.map .corrupt⟩, fun _ => [])
  host x s := down (front x s)
  last f s := down do
    let l ← call (Move.online .look)
    pure (.forged (l.2.2.findIdx fun x => decide (Origin s.1 f.origin x)) f.msg f.sig)

/-- A forgery at level 4 wins the game of Model/Game. -/
def ToGame : Prop := ∀ (G : Setup) A, G.Ok → forgery G 4 A ≤ (game (KeyOnly.stock false false)).chance ((toGame G).run A)
/-- The bound over key-only forgery of ML-DSA-65, for classical adversaries with n oracle calls and M other moves. -/
def AgainstClassical : Prop := ∀ (G : Setup) (M n : ℕ) (A : Threshold.Adversary (scheme G) (Forgery (types G))), G.Ok → Sizes G (5 * (M + 2)) →
  n ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let N : ℝ := 5 * (M + 2) + 2
  forgery G 4 A ≤ KeyOnly.bound G false ((toGame G).run A) ((n + 4096 * N) / 2 ^ 512) + (n + 1024 * N) ^ 2 / 2 ^ 513
/-- The same for adversaries with n queries in superposition in depth d and h classical queries. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ)
  (A : Quantum.Attacker _ (Threshold.Move (scheme G)) Threshold.Move.Reply (Forgery (types G))), G.Ok → Sizes G (5 * (M + 2)) →
  n + d + h ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := 5 * (M + 2) + 2; let v := Gains.quantum n d h
  forgery G 4 A.shadow ≤ KeyOnly.bound G false ((toGame G).run A.shadow) (v.search 1 (4096 * N) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * N) (1 / 2 ^ 512)
end MoulinHelped.Threshold
