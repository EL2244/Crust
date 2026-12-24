import MoulinMajority.LateNames.Statement
import MoulinMajority.Model.Solvers
/-! # Majority Moulin over ideal channels with late names: further claims

The game has late naming, as in Lemma 6 of proofs/resets-moulin-majority.md. This file gives the forms of the bound from the stock signer and from
lattice problems, secrecy from key-only forgery alone, the forger and the finder of keys as algorithms, and checks on the game.

Limits. All limits of `LateNames/Statement` and `MoulinMajority/Statement` hold. The cap on runs is not bounded, and from 2^329 runs on each bound is
at least 1. The form from lattice problems has a quantum form, and the other two bounds are classical alone. The stock signer is the hedged
signer on ideal draws and formatted strings. The reduction to it asks for 2^38 signatures and calls a solver of linear inequalities that is a
specification and no program. The claims on algorithms cover the inner forger and finder, and not the programs around them in the
bounds. Their clause with one call for each call of the adversary asks for one group that codes the answers of all oracles, so it does not
cover an adversary whose register holds an answer of H alone. Calls are counted, and work is not. The solvers run the heavy simulator, which draws about 2^32.3 bits for each ordered pair of
all parties in each session, up to twice: two moves cost 2^46.3 bits at 128 parties, and the number of parties has no cap. The light
simulator is in `LateNames/Light`. `LateNames/Stored` has the consistency of stored shares. Correctness and identification have no late form. No claim maps each
adversary of the game without late names to one of the game with late names: the two games agree for an adversary that names nothing anew, and where no party is corrupt.
No witness wins the game with late names or stores a key after a late name. The two witnesses on names have one corrupt party in a
committee of three or four and fix the name before the streams, so neither uses the power to choose after the deal is seen. The changed
message comes from a pad of round 3 in the proof, and for a resharing the claims read the deal alone. In `LateNames/Main`, simulated and wins_ofLate are lemmas for reductions to
this game and no claims. -/
noncomputable section
namespace MoulinMajority
open Classical Common Finset Real Shared.Games Moulin.Proof MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinMajority.Clean
open Moulin.Proof.Box (X Finds)
namespace KeyOnly
/-- The simulator on the outputs that the reductions keep. -/
def keptLate (G : Setup) (all : Bool) := ({ simulatorLate G with last := fun o z => (simulator G).last (trim all o) z } : Layer ..)
/-- The forger and the finder of keys, each as one layer. -/
def forgingAll (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (keptLate G all).comp ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
def findingAll (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (keptLate G all).comp ((oneKey C κ).comp ((keyFree C).comp (solver C fun o s => (o.2.find? (Finds s.A s.T ·)).getD 0)))
end KeyOnly
namespace LateNames
/-- From EUF-CMA of the stock signer with at most L passes, for L from 814 to 2^64, under the standard's public key, after 2^38 signatures and with the solver S. -/
def UnforgeableFromStockSigner : Prop := ∀ G A n M, Classical G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  (gameLate (KeyOnly.stock false false)).chance A ≤ loss G (fun κ =>
    World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (forgerLate G κ A))) + 1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE and SelfTargetMSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, Classical G A n M → (gameLate (KeyOnly.stock false false)).chance A ≤
  loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forgerLate G κ A)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forgerLate G κ A)) + fixedPoint n M) + collision n M
/-- The same against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableFromLatticesQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  (gameLate (KeyOnly.stock false false)).chance A.shadow ≤ loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (forgerLate G κ A.shadow)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (forgerLate G κ A.shadow)) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- A forgery, a secret for a stored key or a stored share costs two key-only forgeries. The second forger signs a random message
with a found key, in up to 2^17 passes. -/
def SecretFromKeyOnly : Prop := ∀ G A n M pre, Classical G A n M → (gameLate (KeyOnly.stock true false)).chance A ≤ loss G (fun κ =>
  World.rom.nma65 true (KeyOnly.forger G.caps (KeyOnly.innerLate G true κ A)) + (World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17)
    fun k => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ A) (k.1.2, k.2)) + 1 / 2 ^ 171) + fixedPoint n M) + collision n M
/-- The inner forger and finder have the shape of `Model/Solvers`, where calls are counted and work is not. The data are the matrix, the
coins of the seed and the points that the solver has written. -/
def SolversShape : Prop := ∀ (G : Setup) κ all, let C := G.caps
  KeyOnly.Shape (KeyOnly.forgingAll G all κ) (fun _ => true) (fun A => KeyOnly.forger C (KeyOnly.innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written C ·.2.2.2) ∧
  KeyOnly.Shape (KeyOnly.findingAll G all κ) (fun _ => true) (fun A => KeyOnly.finder C (KeyOnly.innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written C ·.2.2.2)
/-- Both are algorithms in the sense of `ForgerIsAlgorithm`. -/
def SolversAreAlgorithms : Prop := ∀ (G : Setup) κ all, let C := G.caps
  (∃ ans, Hop.Reduction (KeyOnly.forgingAll G all κ) Move.isOra (fun _ => true) (fun A => KeyOnly.forger C (KeyOnly.innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written C ·.2.2.2) ans KeyOnly.kinds 1 4522 1) ∧
  ∃ ans, Hop.Reduction (KeyOnly.findingAll G all κ) Move.isOra (fun _ => true) (fun A => KeyOnly.finder C (KeyOnly.innerLate G all κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written C ·.2.2.2) ans KeyOnly.kinds 1 4522 1

/-! ## Checks on the game -/
/-- The game answers an oracle call by one call at the same point, and its host is the run of answerLate. -/
def HostIsAnswer : Prop := (∀ (G : Setup) (α : Type) (last : α → State G → X Bool) z s,
    (gameLate last).host (.online (.ora z)) s = .ask (.inr z) fun o => .ret (o, s)) ∧
  ∀ (G : Setup) (m : Type → Type 1) [Monad m] (μ : Mode G (StateT (State G) m)) x (z : GameState G),
    hostLate μ x z = (fun r => (r.1.1, r.1.2, r.2)) <$> (answerLate Task.plan μ x z.1).run z.2
/-- On each path in the game without late names, no move gives a new name. -/
def EarlyOn {G : Setup} {α : Type} (last : α → State G → X Bool) : Prog (Move G) Move.Reply α → GameState G → Prop
  | .ret _, _ => True
  | .draw _ k, z => ∀ b, EarlyOn last (k b) z
  | .ask x k, z => x.Early z.1 ∧ Leaves (fun r : x.Reply × GameState G => EarlyOn last (k r.1) r.2) ((game last).host x z)
/-- Such an adversary has the same chance in both games, and with no corrupt party the games are equal. -/
def SameGame : Prop := ∀ (G : Setup) (α : Type) (last : α → State G → X Bool),
  (∀ A : Adversary G α, EarlyOn last (A ()) GameState.init → (gameLate last).chance A = (game last).chance A) ∧
  (G.corrupt = ∅ → gameLate last = game last)
/-- The name x moves what dealer i deals to party h. -/
def Shifts {G : Setup} (t : Task G) (i h : Party G) (x : PairStreams × PairStreams) : Prop :=
  dealOn Task.plan t i (renamed (fun _ => none) fun _ => some x) true h ≠ dealOn Task.plan t i (fun _ => none) true h
/-- In some key generation a name moves the deal between two honest parties. After a start and a reply that names nothing, the reply to
round 2 with this name gets messages with different sums in the two games, at each table of streams. -/
def NameChangesMessage : Prop := ∃ (G : Setup) (j h : Party G) (r : Broadcast G) (x : PairStreams × PairStreams), G.Ok ∧ j ≠ h ∧ j ∉ G.corrupt ∧
  h ∉ G.corrupt ∧ Shifts (.keygen 0) j h x ∧ ∀ (μ : Mode G Id) T, (∀ w, μ.table w = T) → (∀ t j, μ.takes t j = true) →
    let w := (answerLate Task.plan μ (.reply 0 r ⟨fun _ => none, 0, ∅⟩) (answerLate Task.plan μ (.start j (.keygen 0)) ⟨[], [], [], []⟩).2).2
    let p : Private G := ⟨fun _ => some x, 0, ∅⟩
    ∃ b b', (answerLate Task.plan μ (.reply 0 r p) w).1 = .sent b ∧ (answer Task.plan μ (.reply 0 r p) w).1 = .sent b' ∧ b.sum ≠ b'.sum
/-- In each key generation or resharing with room for a run, such a name moves the deal in the log of the game, when it comes with the
reply to round 2 after a start and a reply that names nothing. The run starts from the empty world, at any mode with no draw that takes the start. The
mode of the game refuses a resharing there, since no share is stored, so that case is no run of the game. -/
def ShiftMovesLog : Prop := ∀ (G : Setup) (μ : Mode G Id) (t : Task G) (i h : Party G) (x : PairStreams × PairStreams), ¬ t matches .batch .. → t.Ok →
  i ∈ t.parties \ G.corrupt → Shifts t i h x → 0 < G.maxRuns → 0 < t.cap.2 → μ.takes t i = true →
    let r : Broadcast G := { nonces := fun _ => .inl 0 }
    let w := (answerLate Task.plan μ (.reply 0 r ⟨fun _ => none, 0, ∅⟩) (answerLate Task.plan μ (.start i t) ⟨[], [], [], []⟩).2).2
    (w.late Task.plan (.reply 0 r ⟨fun _ => some x, 0, ∅⟩)).runs.map (fun a => a.log.map (·.2.deal true h)) ≠
      w.runs.map fun a => a.log.map (·.2.deal true h)
/-- In some resharing with room for a run, a name moves the deal of an honest old party to an honest new one. -/
def NameMovesResharing : Prop := ∃ (G : Setup) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i h : Party G) (x : PairStreams × PairStreams),
  G.Ok ∧ (Task.reshare S key ρ).Ok ∧ i ∈ S \ G.corrupt ∧ h ∈ G.members ρ \ G.corrupt ∧ Shifts (.reshare S key ρ) i h x ∧
  0 < G.maxRuns ∧ 0 < (Task.reshare S key ρ).cap.2
end LateNames
end MoulinMajority
