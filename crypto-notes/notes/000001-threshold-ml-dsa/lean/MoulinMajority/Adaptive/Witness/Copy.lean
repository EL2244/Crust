import MoulinMajority.Model.Claims
import MoulinMajority.Adaptive.Model.Game
/-! # The copy of the static game is the static game

The game with falls runs a copy of the static model, whose types are new types with the same fields. This file translates between
the two: up goes from the static model to the copy, and down goes back. Each map keeps all fields. A static adversary becomes an
adversary of the copy that translates each move up and each reply down. The claim is that it wins both games with the same chance. -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Common Moulin.Proof
variable {G : Setup} {C : Finset (Party G)}

/-- The setup of the static model with the same parties, committees and caps, and with the corrupt set C. -/
abbrev Setup.static (G : Setup) (C : Finset (Party G)) : MoulinMajority.Setup :=
  ⟨G.n, G.maxRuns, G.maxKeys, G.maxBatches, G.maxReshares, G.maxAttempts, C, G.committee, G.point, G.threshold, G.params⟩

/-! ## Keys, tasks and streams -/
def _root_.MoulinMajority.KeyInfo.up (k : MoulinMajority.KeyInfo) : KeyInfo := ⟨k.runNo, k.keyNo, k.committee, k.rho, k.t⟩
def KeyInfo.down (k : KeyInfo) : MoulinMajority.KeyInfo := ⟨k.runNo, k.keyNo, k.committee, k.rho, k.t⟩
def _root_.MoulinMajority.Task.up : MoulinMajority.Task (G.static C) → Task G
  | .keygen ρ => .keygen ρ
  | .batch S k K => .batch S k.up ⟨K.attempts, K.slots, K.signerCount⟩
  | .reshare S k ρ => .reshare S k.up ρ
def Task.down (C : Finset (Party G)) : Task G → MoulinMajority.Task (G.static C)
  | .keygen ρ => .keygen ρ
  | .batch S k K => .batch S k.down ⟨K.attempts, K.slots, K.signerCount⟩
  | .reshare S k ρ => .reshare S k.down ρ
def _root_.MoulinMajority.Use.up : MoulinMajority.Use → Use
  | .point b => .point b | .deal b => .deal b | .opening n => .opening n | .rounding => .rounding | .online => .online
def Use.down : Use → MoulinMajority.Use
  | .point b => .point b | .deal b => .deal b | .opening n => .opening n | .rounding => .rounding | .online => .online
/-- The streams of a pair of parties in both orders. -/
def upPair (p : MoulinMajority.PairStreams × MoulinMajority.PairStreams) : PairStreams × PairStreams := (fun u => p.1 u.down, fun u => p.2 u.down)
def downPair (p : PairStreams × PairStreams) : MoulinMajority.PairStreams × MoulinMajority.PairStreams := (fun u => p.1 u.up, fun u => p.2 u.up)

/-! ## Messages and replies -/
def _root_.MoulinMajority.Message.up (b : MoulinMajority.Message (G.static C)) : Message G := ⟨b.sum, b.toCoordinator, b.entry, b.deal, b.seeds, b.covered⟩
def Message.down (C : Finset (Party G)) (b : Message G) : MoulinMajority.Message (G.static C) := ⟨b.sum, b.toCoordinator, b.entry, b.deal, b.seeds, b.covered⟩
def _root_.MoulinMajority.Broadcast.up (r : MoulinMajority.Broadcast (G.static C)) : Broadcast G :=
  ⟨r.sum, r.word, r.list, r.nonces, r.sid, r.audited, r.rows, r.request, r.aux⟩
def Broadcast.down (C : Finset (Party G)) (r : Broadcast G) : MoulinMajority.Broadcast (G.static C) :=
  ⟨r.sum, r.word, r.list, r.nonces, r.sid, r.audited, r.rows, r.request, r.aux⟩
def _root_.MoulinMajority.Step.up : MoulinMajority.Step → Step
  | .other => .other | .commit => .commit | .w A x => .w A x | .testValue c => .testValue c | .accept v => .accept v
def Step.down : Step → MoulinMajority.Step
  | .other => .other | .commit => .commit | .w A x => .w A x | .testValue c => .testValue c | .accept v => .accept v
def _root_.MoulinMajority.Transcript.up (d : MoulinMajority.Transcript (G.static C)) : Transcript G := ⟨d.task.up, d.past.map (·.up)⟩
def Transcript.down (C : Finset (Party G)) (d : Transcript G) : MoulinMajority.Transcript (G.static C) := ⟨d.task.down C, d.past.map (·.down C)⟩
def upTag (τ : MoulinMajority.Tag (G.static C)) : Tag G := (τ.1, τ.2.1.up, τ.2.2)
def downTag (C : Finset (Party G)) (τ : Tag G) : MoulinMajority.Tag (G.static C) := (τ.1, τ.2.1.down C, τ.2.2)
def _root_.MoulinMajority.Private.up (p : MoulinMajority.Private (G.static C)) : Private G := ⟨fun j => (p.named j).map upPair, p.received, p.spoiled⟩
def _root_.MoulinMajority.Response.up : MoulinMajority.Response (G.static C) → Response G
  | .quiet => .quiet | .sent b => .sent b.up | .complaint j => .complaint j | .disclosed k d => .disclosed (fun j => upPair (k j)) d
def Response.down (C : Finset (Party G)) : Response G → MoulinMajority.Response (G.static C)
  | .quiet => .quiet | .sent b => .sent (b.down C) | .complaint j => .complaint j | .disclosed k d => .disclosed (fun j => downPair (k j)) d

/-! ## Moves, outputs and adversaries -/
def _root_.MoulinMajority.OnlineMove.up : MoulinMajority.OnlineMove (G.static C) → OnlineMove G
  | .ora z => .ora z | .next c r p => .next c r.up p.up | .sign c ts m => .sign c ts m | .look => .look
def _root_.MoulinMajority.Move.up : MoulinMajority.Move (G.static C) → Move G
  | .start j t => .start j t.up | .reply c r p => .reply c r.up p.up | .abort c => .abort c | .look => .look | .online x => .online x.up
/-- The reply to a move, up. -/
def upReply : (x : MoulinMajority.Move (G.static C)) → x.Reply → x.up.Reply
  | .start .., r | .reply .., r | .abort _, r | .online (.next ..), r | .online (.sign ..), r => r.up
  | .look, r => (r.1.map upTag, r.2)
  | .online (.ora _), r => r
  | .online .look, r => (r.1.map upTag, r.2.1.map (·.up), r.2.2.map fun y => (y.1, y.2.up))
/-- The reply to a move, down. -/
def downReply : (x : MoulinMajority.Move (G.static C)) → x.up.Reply → x.Reply
  | .start .., r | .reply .., r | .abort _, r | .online (.next ..), r | .online (.sign ..), r => r.down C
  | .look, r => (r.1.map (downTag C), r.2)
  | .online (.ora _), r => r
  | .online .look, r => (r.1.map (downTag C), r.2.1.map (·.down), r.2.2.map fun y => (y.1, y.2.down))
def _root_.MoulinMajority.Win.up : MoulinMajority.Win → Win
  | .forged no m σ => .forged no m σ | .key no s => .key no s | .shareModP no x => .shareModP no x | .shareModQ no y => .shareModQ no y
/-- A static adversary as an adversary of the copy. -/
def upAdversary (A : MoulinMajority.Adversary (G.static C) MoulinMajority.Win) : Adversary G Win :=
  fun i => MoulinMajority.Win.up <$> (A i).via fun x => downReply x <$> call x.up

/-- Each setup of the static model comes from a setup of the copy, and the two premises on setups agree. Each adversary of the copy
comes from a static adversary, and a static adversary wins the static game and the copy at its corrupt set with the same chance. -/
def CopyIsStatic : Prop := (∀ S : MoulinMajority.Setup, ∃ (G : Setup) (C : Finset (Party G)), G.static C = S) ∧
  ∀ (G : Setup) (C : Finset (Party G)), letI := Bad.of C; (G.Ok ↔ (G.static C).Ok) ∧ Function.Surjective (upAdversary (C := C)) ∧
    ∀ onMu (A : MoulinMajority.Adversary (G.static C) MoulinMajority.Win),
      (game (adversaryWins onMu)).chance (upAdversary A) = (MoulinMajority.game (MoulinMajority.adversaryWins onMu)).chance A
end MoulinMajority.Adaptive
