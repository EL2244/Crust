import MoulinHelped.Live.Faithful
import MoulinHelped.Live.Signatures
/-! # Liveness of helped Moulin: the network

The coordinator of Live/Coordinator runs beside corrupt parties that follow the protocol, with the exceptions that Live/Faithful names. They run key generation until
it ends well, at most a set number of times. Then the coordinator leaves out the parties named as late, runs n batches, each with one
session on the message, in six rounds or in four as the driver says, and forms the signatures (Live/Signatures). -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The summary of the run, the records of the sessions and the outcomes. -/
abbrev Output (G : Setup) := RunSummary G × List (SessionRecord G) × List (Outcome G)
/-- The first n batches of a lifetime of n + 1 batches, each of which has a session left. -/
def firstBatches (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Recording G ((Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G))
  | 0, p => pure ((p, []), [])
  | n + 1, p => do
    let a ← Recording.askCorrupt {} none
    let (p, some (i :: W)) := p.pick key.committee a.search | pure ((p, []), [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let ((y, signed), l₀) ← Recording.batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ (n + 1)
    let p := if signed then { p with failed := false } else p
    let ((p', l), l₁) ← firstBatches key K n (y.elim p (p.note key.committee (i :: W)))
    pure ((p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l), l₀ ++ l₁)
/-- The coordinator with the cheaters, where it starts from the late parties and stops after these n batches. -/
def Cheaters.withFirstBatches (B : Cheaters G) (n : ℕ) : Adversary G (RunSummary G × List (SessionRecord G)) := fun _ =>
  let p : Recording G _ := do let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom a))
  (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
/-- The coordinator that forms signatures, which also gives the records of its sessions. -/
def Cheaters.withRecords (B : Cheaters G) (n : ℕ) : Adversary G (Output G) := fun u => do
  let (tale, ws) ← B.withFirstBatches n u
  let outs ← ws.mapM fun w => w.outcomes.via fun z => call (Move.online (.ora z))
  pure (tale, ws, outs.flatten)
/-- The driver that requests all attempts of a ready batch in one session on the message m, short if fast is set. -/
def oneSession (ρ runs tries : ℕ) (search : Search G) (m : Bytes) (late : Finset (Party G)) (fast : Bool) : Driver G :=
  ⟨ρ, runs, tries, search, fun p => some ((List.range 32).filter (p.image · ≠ none), m), true, late, fast⟩
/-- The network: the coordinator for n batches, beside the corrupt parties of Live/Faithful. -/
def network (D : Driver G) (n : ℕ) : Adversary G (Output G) := Cheaters.withRecords (faithful D (n + 1)).lift n
/-- The caps leave room for the runs and attempts. -/
structure Room (G : Setup) (ρ runs n : ℕ) : Prop where
  (runCap : (runs + n) * #(G.members ρ) ≤ G.maxRuns) (keyCap : runs ≤ G.maxKeys) (batchCap : n ≤ G.maxBatches) (attemptCap : 32 * n ≤ G.maxAttempts)
/-- At most N - max(T, 2 f + 1) parties are left out as late. Among the others the coordinator does not pack, and the least max(T, 2 f + 1)
are honest. -/
structure Choice (G : Setup) (ρ : ℕ) (late : Finset (Party G)) : Prop where
  few : #late + G.minBatch ρ ≤ #(G.members ρ)
  plain : G.f ρ < 3 ∨ #(G.members ρ \ late) < 2 * G.f ρ + 3
  honestFirst : ∀ j ∈ ((G.members ρ \ late).sort (· ≤ ·)).take (G.minBatch ρ), j ∉ G.corrupt
end MoulinHelped.Live
