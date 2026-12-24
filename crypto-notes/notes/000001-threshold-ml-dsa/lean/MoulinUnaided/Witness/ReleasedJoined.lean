import MoulinUnaided.Proof.Joined.PathGame
import MoulinUnaided.Statement.ReleasedJoined
/-! # Late approval on the lattice engine: the goal can be reached, an honest run signs, and the goal differs from the early one

Two honest parties hold the key at `T = 2`, and no party is corrupt. The relays are those of `JoinedPath`, and one more that stops after
round 3. Each is written once, for any answers of the scheme's game, so that one program plays with late notes and with early ones.
The positive chances are shown along one path, on which the key, the matrix and the nonce are 0 and the hash is constant. They say
nothing on how often. -/
noncomputable section
namespace MoulinUnaided.Joined.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinUnaided.Engine.Witness (relaysAt toldBy)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay com request oracle)
open _root_.MoulinUnaided.Joined.Path (pair made loaded keygen sign go round vow built)

/-- The answers of the scheme's game. -/
abbrev Answers := (x : Move (scheme caps)) → Config (scheme caps) → Prog Oracle Oracle.Answer (x.Reply × Config (scheme caps))
variable {γ : Type}
/-- The protocol that follows the engine, with the answers `h` and the goal `win`. `Joined.rest` and `Late.rest` are two cases. -/
@[reducible] def restBy (h : Answers) (win : Goal (scheme caps) γ) : Engine.Rest (pair.setup ∅ 2) γ :=
  { Joined.rest caps pair ∅ 2 with
    answer x w := (fun r => (r.1, r.2, w.2)) <$> gate caps w.2 h x w.1
    last a w := (decide ·) <$> win a w.1 }
abbrev Player (h : Answers) (win : Goal (scheme caps) γ) := Prog (Engine.Move (restBy h win).face) Engine.Move.Reply
variable {h : Answers} {win : Goal (scheme caps) γ}
/-- A session of the engine, in which the relay passes all messages on. Its runs have the numbers from `o`. -/
def session (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player h win (Option Unit) := ofCoins (relaysAt o t (layout t) ((kindOf t).last + 4) v)
def below (x : Move (scheme caps)) : Player h win (Option x.Reply) := call (Engine.Move.base (F := (restBy h win).face) (Sum.inl x))
/-- A move of the scheme's game, as a move of the joined game. -/
def move : (x : Move (scheme caps)) → Player h win x.Reply
  | .oracle z => (·.getD (Oracle.law z).support_nonempty.some) <$> below (.oracle z)
  | .step i n x => Option.join <$> below (.step i n x)
  | .corrupt i => Option.join <$> below (.corrupt i)
  | .ideal c x => Option.join <$> below (.ideal c x)
/-- Key generation on the engine, and the rounds that open the key. -/
def opening : Player h win Key := do let _ ← session 0 made ⟨0, Witness.key0, 0, 0⟩; keygen.via move
/-- A bet that `t₁ = 0`: a short `z` with no hints. -/
def bet (key : Key) (msg : Bytes) : Relay Sig := do
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨take 48 y, offsetVec 0, fun _ => false⟩
/-- The forger bets right after key generation. -/
def forger (msg : Bytes) : Player h win (Forgery τ) := do
  let key ← opening; let sig ← (bet key msg).via move; pure ⟨⟨key, com⟩, msg, sig⟩
/-- A batch on the engine, and the public part of the nonce of attempt 0, read from the replies that the first run got. -/
def batched (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player h win (Option (Vec 5 Fp × Vec 6 Fp)) := do
  let r ← session o t v; let l ← call Engine.Move.look
  pure (r.bind fun _ => l[o]?.bind fun x => (toldBy (layout t) x.2.1.2).map fun told => pubOf t (unlisted told) 0)
/-- Rounds after the engine, in which the relay stops at the first refused move or missing sum. -/
def later {α : Type} (p : Relay α) : OptionT (Player h win) α := OptionT.mk ((MoulinUnaided.Witness.Stops.stopping p).via move)
/-- The honest relay: key generation, a batch of four attempts on the engine, its load, and one attempt, which party 0 coordinates in its
run 3. It stops if a session does not pass. -/
def relay (msg : Bytes) : Player h win (Session τ × Request τ) :=
  (fun key => let k := key.getD default; (⟨⟨k, com⟩, 0, 3⟩, request k msg)) <$> OptionT.run do
    OptionT.mk (session 0 made ⟨0, Witness.key0, 0, 0⟩); let key ← later keygen
    let pub ← OptionT.mk (batched 2 loaded ⟨1, key, 0, 0⟩)
    later (sign key pub msg); pure key
/-- The load of the batch. -/
def load (key : Key) : Relay In := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  let (_, _, d) ← round 1 (.inl (.other (.batch 1 0 {0, 1} .small))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 1 y ⟨1, t, none, [y]⟩; Path.both 1 (.inr .go); pure y
/-- A step of party `i` in the run of the attempt, and whether the board shows that the party acted. -/
def acts (i : ℕ) (x : Command τ ⊕ In) : Relay Bool := do
  let _ ← Witness.look .heads; let _ ← go i 2 x
  pure (!((← Witness.look .heads).getD []).isEmpty)
/-- Rounds 2 and 3, and whether both parties acted in round 3. -/
def rounds23 (key : Key) (y : In) (msg : Bytes) : Relay Bool := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  let w := (← Witness.look (.sum (Place.at ⟨1, t, some (0, msg), [y]⟩))).join.getD 0
  let (_, _, v) ← round 2 (.inr (.W (w .W))) ⟨1, t, some (0, msg), [.W (w .W), y]⟩
  let a ← acts 0 (.inr (.v (v .v))); let b ← acts 1 (.inr (.v (v .v))); pure (a && b)
/-- Rounds 1 to 3 of an attempt, and then the bet on its message. The relay names the key only if both parties acted in rounds 1 and 3. -/
def halt (key : Key) (msg : Bytes) : Relay (Forgery τ) := do
  let y ← load key; let a ← acts 0 (.inl (.sign (request key msg))); let b ← acts 1 (.inl (.sign (request key msg)))
  let c ← rounds23 key y msg; let sig ← bet key msg
  pure ⟨⟨key, if a ∧ b ∧ c then com else { com with parties := ∅ }⟩, msg, sig⟩
def halter (msg : Bytes) : Player h win (Forgery τ) := do
  let key ← opening; let _ ← session 2 loaded ⟨1, key, 0, 0⟩; (halt key msg).via move
/-- The premises of `Late.Secure` at the order `2^12`, with `k` calls of the oracles and `M` other moves. -/
def Meets (A : Attacker caps pair ∅ 2) (k M : ℕ) : Prop := pair.Ok ∅ ∧ caps.names = 1 ∧ IdealSigner.Range caps.signer 4096 ∧
  (∀ i, Law.Calls (isOracle caps) (A i) k) ∧ Sends (isOracle caps) A M ∧ k + 558 * M ≤ 2 ^ 256
/-- **The goal is no empty event**, for a forger that meets the premises. -/
def Forges : Prop := ∀ msg, let A : Attacker caps pair ∅ 2 := fun _ => forger (h := answer caps) (win := (model caps).unreleased 4) msg
  Meets A 4 128 ∧ 0 < forgery caps 4 A
/-- **An honest run through both halves can end in a valid signature** that the honest coordinator notes, with the notes of late approval.
The signature is built from the signers' own nonce and the sums of their four rounds. -/
def Delivers : Prop := ∀ msg, 0 < (((restBy (answer caps) built).after layout).real (rules 4)).chance fun _ => relay msg
/-- **A message on which each honest signer acted in rounds 1 and 3 can carry a forgery.** The relay asks for no round 4. Control: the same
relay never wins in the game of `Joined`, where a message counts as signed from round 1. -/
def Separates : Prop := ∀ msg, let A : Attacker caps pair ∅ 2 := fun _ => halter (h := answer caps) (win := (model caps).unreleased 4) msg
  Meets A 4 256 ∧ 0 < forgery caps 4 A ∧ Joined.forgery caps (Z := pair) (C := ∅) (R := 2) 4
    (fun _ => halter (h := (model caps).answer) (win := (model caps).unanswered 4) msg) = 0
end MoulinUnaided.Joined.Late.Witness
