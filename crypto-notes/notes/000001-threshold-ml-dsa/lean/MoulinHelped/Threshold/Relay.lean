import Common.Threshold.Coordinated
import MoulinHelped.Model.Correct
import MoulinHelped.Threshold.Claims
/-! # The scheme with an honest coordinator, and a network that carries the moves of Model/Game

The scheme of Threshold/Statement leaves the coordinator to the adversary. Here each machine also takes the coordinator's last step
(Common/Threshold/Coordinated): from a rounded commitment and a response it picks the challenge, forms the signature and verifies it.
Forgery is no more likely. Each program B that plays the game of Model/Game becomes a network: it hands each move to the party whose
run the move names, and at the end it hands B's values to an honest signer as coordinator. A signer gets the opening of a session as a
request to approve, and a helper gets it as an order to assist. The opening of a short session takes two steps: the approval, then the pad.

Limits. `RelayReaches` carries a chance from one game to the other and shows no signing by itself. It ties B's values to no message
of a signer, so a B that forges meets its premise. It has content for a B whose code is printed, whose values come from the signers' messages and whose chance is proved, as in Live/Reach. The fitting
of lists or the summing of messages, the public part of the nonce and the choice of attempts stay with B. The file covers helped Moulin
with both online phases, and the bound from key-only forgery. It does not cover the bounds from EUF-CMA and from the lattice problems. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Threshold
open Classical Function Shared.Games Moulin.Proof Common Common.Threshold
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- The coordinator's last step reads the rounded commitment and the response without the offset. -/
def forming (G : Setup) : (scheme G).Forming (Digits × Vec 5 Fq) where
  quiet := (.quiet, none)
  form _ r x := do
    let A ← call (Ora.a r.share.key.1); let pk : PK := ⟨r.share.key.1, A, r.share.key.2⟩
    let p ← pickOffset (G.params r.share.com.label).row hash A (← digest hash pk r.msg) x.1
    pure (p.map fun p => Correct.assemble pk x.1 p (x.2 + Correct.offset p.k))
/-- The model of Threshold/Statement, for the scheme with the coordinator. -/
abbrev coordinated (G : Setup) : Model (forming G).scheme := (model G).coordinated (forming G)

/-! ## The network -/
/-- What the network keeps: the log, each party's public record of its runs, and the next label. -/
structure Relay (G : Setup) where (log : Log (scheme G)) (records : Party G → Machine G) (next : ℕ)
/-- Programs that make moves of the common game. -/
abbrev Net (G : Setup) := Prog (Threshold.Move (scheme G)) Threshold.Move.Reply
/-- The network reads the resource in its own name. -/
def see : Net G (View G) := (·.getD ⟨[], 0, [], [], []⟩) <$> call (Threshold.Move.ideal (S := scheme G) none .look)
/-- The answers that a party got in one step: the view v before its act, the response y and the view v' after. -/
def replay (v : View G) (y : Response G) (v' : View G) : (a : Ask G) → Bool → Net G (a.Ans × Bool)
  | .look, b => pure (if b then v' else v, b)
  | .act _, _ => pure (y, true)
variable (s : Relay G)
/-- The network gives the input x to run n of party j, and follows the party's record by the party's own code. -/
def Relay.give (j : Party G) (n : ℕ) (x : Command (types G) ⊕ In G) : Net G (Response G × Relay G) := do
  let v ← see; let o ← call (Threshold.Move.step (S := scheme G) j n x); let v' ← see
  let some (out, l) := o | pure (.quiet, s)
  let r ← (step j (s.records j) n x).serve (replay v out.1 v') false
  pure (out.1, ⟨s.log.add (.step j n x out l), update s.records j r.1.2, s.next + 1⟩)
/-- The input that carries a move, with the party and the run that get it. -/
def Relay.Carries : Move G → Party G × ℕ × (Command (types G) ⊕ In G) → Prop
  | .start i t, (j, n, x) => t.Ok ∧ i ∉ G.corrupt ∧ j = i ∧ n = s.next ∧ x = .inl (commandOf t)
  | .reply c r p, (j, n, x) => x = .inr (.reply r p) ∧ ∃ d, (s.records j).lookup n = some (.early c d)
  | .abort c, (j, n, x) => x = .inr .stop ∧ ∃ d, (s.records j).lookup n = some (.early c d)
  | .online (.next c r p), (j, n, x) => x = .inr (.reply r p) ∧ ∃ d b, (s.records j).lookup n = some (.late c d b)
  | .online (.sign c ts m), (j, n, x) => n = s.next ∧ ∃ n₀ d S key K sid, (n₀, .late c d true) ∈ s.records j ∧ d.sid = some sid ∧
      d.task = .batch S key K ∧ x = .inl (if j ∈ d.task.signers then .sign ⟨holding G key, d.task.signers, m, .attempts sid ts false⟩
        else .other (.assist sid ts m))
  | .online (.fastSign c ts m _), (j, n, x) => n = s.next ∧ ∃ n₀ d S key K sid, (n₀, .late c d true) ∈ s.records j ∧ d.sid = some sid ∧
      d.task = .batch S key K ∧ j ∈ d.task.signers ∧ x = .inl (.sign ⟨holding G key, d.task.signers, m, .attempts sid ts true⟩)
  | .online (.fastNext c r v), (j, n, x) => x = .inr (.onward r v) ∧ (s.records j).lookup n = some (.short c)
  | _, _ => False
/-- A move that names no waiting run gets no response. -/
def Relay.send (x : Move G) : Net G (Response G × Relay G) :=
  if h : ∃ a, s.Carries x a then s.give h.choose.1 h.choose.2.1 h.choose.2.2 else pure (.quiet, s)
/-- The opening of a short session: the signer approves the request, and then gets the pad v in the same run. -/
def Relay.brief (x : Move G) (v : Vals) : Net G (Response G × Relay G) :=
  if h : ∃ a, s.Carries x a then do
    let r ← s.give h.choose.1 h.choose.2.1 h.choose.2.2; r.2.give h.choose.1 h.choose.2.1 (.inr (.pad v))
  else pure (.quiet, s)
/-- The moves that the network carries: no reply names a message, and no move asks which step a session would send next, since the
scheme has no such call. -/
def Carried : Move G → Prop | .online (.peek ..) => False | x => Unnamed x
/-- The network's answer to each move of Model/Game. -/
def carry : (x : Move G) → Relay G → Net G (x.Reply × Relay G)
  | .look, s => (fun v => ((v.tags, v.runs), s)) <$> see
  | .online .look, s => (fun v => ((v.tags', v.steps, v.keys), s)) <$> see
  | .online (.ora z), s => (·, s) <$> call (Threshold.Move.oracle z)
  | .online (.peek ..), s => pure (.other, s)
  | x@(.online (.fastSign _ _ _ v)), s => s.brief x v
  | x@(.start ..), s | x@(.reply ..), s | x@(.abort _), s | x@(.online (.next ..)), s | x@(.online (.sign ..)), s
  | x@(.online (.fastNext ..)), s => s.send x

/-- What a program names at its end: an online phase by its first transcript, and the values for the coordinator. The flag marks a
short session. -/
structure Opened (G : Setup) where
  (holders : Finset (Party G)) (key : KeyInfo) (size : Size) (attempts : List ℕ) (msg : Bytes) (short : Bool)
  (past : List (Broadcast G)) (sid : SessionId G) (values : Digits × Vec 5 Fq)
/-- The first transcript of the phase. -/
def Opened.transcript (o : Opened G) : Transcript G :=
  ⟨.batch o.holders o.key o.size, { request := (o.attempts, o.msg), fast := o.short } :: o.past⟩
/-- The signers that the batch names. -/
def Opened.signers (o : Opened G) : Finset (Party G) := o.transcript.task.signers
/-- The request that the signers approved. -/
def Opened.request (o : Opened G) : Request (types G) := ⟨holding G o.key, o.signers, o.msg, .attempts o.sid o.attempts o.short⟩
/-- The values give a valid signature, and each honest signer has sent the first message of that phase. -/
def opens (o : Opened G) (s : State G) : X Bool := do
  let .signature σ ← (forming G).finish () o.request o.values | pure false
  pure (decide ((← (scheme G).verify () o.request.share.key o.msg σ) ∧ o.transcript.task.Ok ∧ o.attempts ≠ [] ∧
    o.transcript.sid = some o.sid ∧ s.Signed o.transcript))
/-- The session: the least honest signer, or i where there is none, coordinates under a new label, and the log shows the holding in which the key was born. -/
def Relay.session (i : Party G) (o : Opened G) : Session (types G) :=
  have : Nonempty (Holding (types G)) := ⟨o.request.share⟩
  ⟨epsilon fun h => s.log.Born h ∧ (model G).Line s.log true h o.request.share, (o.signers \ G.corrupt).min.getD i, s.next⟩
/-- The network of a program B. The party i stands in where B names no honest signer. -/
def relay (i : Party G) (B : Adversary G (Opened G)) : Threshold.Adversary (forming G).scheme (Session (types G) × Request (types G)) :=
  (forming G).deliver fun _ => (fun r => ⟨r.2.session i r.1, r.1.request, r.1.values⟩) <$>
    (B ()).serve carry ⟨⟨(), G.corrupt.toList.map .corrupt⟩, fun _ => [], 0⟩

/-- If B makes carried moves alone and its values give a signature but for the chance ε, its network reaches one but for ε. -/
def RelayReaches : Prop := ∀ (G : Setup) i (B : Adversary G (Opened G)) (ε : ℝ), G.Ok → Law.Calls (fun x => decide ¬ Carried x) (B ()) 0 →
  1 - ε ≤ (game opens).chance B → (coordinated G).Reaches (.random Ora.law) G.corrupt (relay i B) ε
/-- The bound on forgery holds for the scheme with the coordinator, whose last step makes at most 40 calls. -/
def UnforgeableCoordinated : Prop := ∀ (G : Setup) (M n : ℕ) (level : Fin 5) (A : Threshold.Adversary (forming G).scheme (Forgery (types G))),
  G.Ok → Clean.Sizes G (5 * (M + 2)) → n + 40 * M ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let B := (toGame G).run ((forming G).strip G.corrupt A)
  (coordinated G).adv (.random Ora.law) G.corrupt ((coordinated G).unapproved level) A ≤
    loss G (fun κ => World.rom.nma65 true (forger G κ B) + fixedPoint (n + 40 * M) (5 * (M + 2))) + collision (n + 40 * M) (5 * (M + 2))
/-- The same against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableCoordinatedQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ) (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (forming G).scheme) Threshold.Move.Reply (Forgery (types G))), G.Ok → Clean.Sizes G (5 * (M + 4)) →
  n + d + h ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := 5 * (M + 4) + 2; let v := Gains.quantum n d h; let B := (toGame G).run ((forming G).strip G.corrupt A.shadow)
  (coordinated G).adv (.random Ora.law) G.corrupt ((coordinated G).unapproved level) A.shadow ≤ loss G (fun κ =>
    World.rom.nma65 true (forger G κ B) + v.search 1 (4096 * N + 40 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * N + 40 * (M + 2)) (1 / 2 ^ 512)
/-- Moves of the common game, as code of a layer with no oracle of its own. -/
def low (p : Net G α) : Prog (Threshold.Move (scheme G) ⊕ Empty) (Two Threshold.Move.Reply Nothing) α := p.via fun x => call (Sum.inl x)
/-- The translation `strip` as a layer. -/
def stripLayer (G : Setup) : Layer (Unit × (Party G → Option (forming G).scheme.State)) (Threshold.Move.Reply (S := (forming G).scheme))
    (Forgery (types G)) (Unit × (Party G → Option (Machine G))) (Threshold.Move.Reply (S := scheme G)) (Forgery (types G)) where
  σ := Log (forming G).scheme × (Party G → Requests (types G))
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure ((y.1, fun i => (y.2 i).map (·, y.1, [])), ⟨y.1, G.corrupt.toList.map .corrupt⟩, fun _ => (y.1, []))
  host x s := low ((forming G).answer x s)
  last f _ := pure f
/-- The forger in these bounds is the run of one layer, and a quantum algorithm around a quantum adversary, as in `ForgerIsAlgorithm`. It
makes at most 54,304 (N + 2) calls of its own for N moves. -/
def CoordinatedForgerIsAlgorithm : Prop := ∀ (G : Setup) κ, ∃ ans, Hop.Reduction ((stripLayer G).comp ((toGame G).comp (KeyOnly.forging G false κ)))
  Threshold.Move.isOracle (fun _ => true) (fun A => forger G κ ((toGame G).run ((forming G).strip G.corrupt A)))
  (fun s => ((), (), (), (), (s.2.2.2.2.1.1, s.2.2.2.2.1.2.1), s.2.2.2.2.2.set))
  (fun d => True ∧ True ∧ Moulin.Proof.Chain.Written G.caps d.2.2.2.2.2) ans KeyOnly.kinds 1 54304 1
end MoulinHelped.Threshold
