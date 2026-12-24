import MoulinHelped.Model.Solvers
/-! # Solvers that draw streams for the parties of a session, and at an abort for the others

The simulator of `Model/Claims` draws streams for all pairs of parties of the game, in each session. The light
simulator draws them for the pairs of the session's parties, at most 256 whatever the number of committees. An abort
discloses the streams that a party shares with each party of the game. So at a disclosure the light simulator draws
the streams for the honest parties outside the session, as many as the game's reply holds. The two simulators have one
distribution for each adversary, and so have the solvers over them.

At an abort the draw has about 2^33 bits for each party outside the session, and no cap bounds the number of parties.
So the work falls from the square of that number to the number itself. A session draws 38 streams of 2^21 pairs of values for each
ordered pair of its parties, up to twice: 2^41.25 pairs at 128 parties. No claim here measures these draws. -/
open MoulinMajority MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.LightSimulator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer)
open Quantum (Same)
open Moulin.Proof.Chain (Written)
variable {G : Setup}

/-- The old and the new parties of a task. -/
def partiesOf (t : Task G) : Finset (Party G) := t.parties ∪ t.receivers
/-- Uniform streams for the pairs of s, and 0 for all other pairs. -/
def pairStreams (s : Finset (Party G)) : PMF (Table G) :=
  (unif (s → s → PairStreams)).map fun u i j => if h : i ∈ s ∧ j ∈ s then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
/-- The simulator's first commit from its draws on: π gives the later pads, and u the uniform secrets. -/
def commitWith (w : World G) (a : PrepRun G) (κ : PrepResult G) (h : Party G) (π : Table G) (u : Fin 3 → Fin 5912 → Twin) :
    OverIdeal (Party G → OutputShares) := do
  let t := a.transcript.task; let tot := w.secrets a κ; let test := only fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])
  let (aim, own) : OutputShares × Vals ← match t with
    | .keygen ρ => do
      let of := (← call (IdealSigner.Call.key (G.params ρ))).getD 0
      let D := (← under of (.mask 0 (a.transcript.reply 1).sid)).getD 0; let ω := (← under of (.seed 0)).getD 0
      let Xi := (← under of (.sums 0)).getD 0; let (b, Tz) := (← under of .publish).getD ((false, false), 0)
      pure (fun | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .seedCoin => ofP (nth ω) | .quotient => ofP ((q : Moulin.Fp)⁻¹ • nth Tz)
                | .tieMask => cut (21, 1301) (nth (u 0)) | .macKeys => cat (16, 32) 0 (cut (2952, 1296) (nth (u 1))) | .tagTest => test (nth (u 2))
                | _ => 0, fun k => (if k < 1280 then -nth D k else nth Xi (k - 1280) : ℤ))
    | .batch _ key K => do
      let o := (w.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w.own; let c := candidateOf t (a.transcript.reply 3)
      let R ← sample (each 32 fun _ => t.excess); let ρ (τ : ℕ) := nth R τ - w.otherDithers a.transcript h (c τ)
      let _ ← each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * w.committed.length + b) fun i =>
        both (fun k => (tot (.nonce (4 * b + i)) k).1 - t.plan.additiveShare t h o (2816 * c (4 * b + i) + k)) - unlift t.row (ρ (4 * b + i))))
      pure (fun | .keyMask => cut (2816, 0) (nth (u 0))
                | .nonce τ => ofQ fun k => (tot (.nonce τ) k).2 - (flat (t.plan.roundedShare t h o (c τ) - ρ τ) k : ℤ) | _ => 0, 0)
    | .reshare .. => do
      let x := if w.Doomed a.transcript then tot .keyMask else cat (5912, 2608) (nth (u 0)) (nth (u 2))
      pure (fun | .keyMask => cat (5912, 2608) x (test (skip (5912, 2608) x)) | _ => 0, 0)
  pure fun j => shiftTo t tot aim j + Pi.single .pad (padOver j (t.padSet j \ G.corrupt) (fun i => (π j i, π i j)) .online) +
    Pi.single .wideMask (if j = h then own else 0)
/-- The first commit, with streams for the session's parties alone. -/
def firstCommit (w : World G) (a : PrepRun G) (κ : PrepResult G) : OverIdeal (Party G → OutputShares) := (a.transcript.task.holders \ G.corrupt).min.elim (pure 0) fun h => do
  commitWith w a κ h (← sample (pairStreams (partiesOf a.transcript.task))) (← sample (unif _))
/-- The simulator's steps, where a new session draws streams for the pairs of s. -/
def mode (s : Finset (Party G)) : Mode G (StateT (State G) OverIdeal) :=
  { MoulinHelped.mode Sim.hooks firstCommit with table := fun _ z => (·, z) <$> sample (pairStreams s) }
/-- What an abort discloses: fresh streams for each honest party outside the session. -/
def disclose (a : PrepRun G) : Response G → PMF (Response G)
  | .disclosed keys d => (unif ({j // j ∉ partiesOf a.transcript.task} → PairStreams × PairStreams)).map fun v => .disclosed (fun j =>
      if h : j ∉ partiesOf a.transcript.task ∧ j ∉ G.corrupt ∧ a.own.1.named j = none then v ⟨j, h.1⟩ else keys j) d
  | y => pure y
/-- The light simulator's answer to a move. -/
def host : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)
  | .abort c, z => do
    let y ← MoulinHelped.host (mode ∅) (.abort c) z
    (·, y.2) <$> sample (z.1.runs[c]?.elim (pure y.1) (disclose · y.1))
  | .reply c r p, z => MoulinHelped.host (mode (z.1.runs[c]?.elim ∅ fun a => partiesOf a.transcript.task)) (.reply c r p) z
  | x, z => MoulinHelped.host (mode ∅) x z
/-- The light simulator, with the first and last steps of the simulator of `Model/Claims`. -/
def simulator (G : Setup) := { MoulinHelped.simulator G with host := fun x z => lowered (host x z) }

open MoulinHelped.KeyOnly
/-- The light simulator on the outputs that the key-only reductions keep. -/
def trimmed (G : Setup) (all : Bool) := { simulator G with last := fun o z => (simulator G).last (trim all o) z }
/-- The key-only forger over the light simulator. -/
def forging (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmed G all).comp ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
/-- The finder of keys over the light simulator. -/
def finding (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmed G all).comp ((oneKey C κ).comp ((keyFree C).comp (solver C fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0)))
/-- The solver of MLWE over the light simulator. -/
def deciding (G : Setup) (κ : ℕ) := let C := G.caps; (simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C)))
/-- The solver of SelfTargetMSIS over the light simulator. -/
def solving (G : Setup) (κ : ℕ) := let C := G.caps; (simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C)))
/-- The run of the layer has the distribution of F beside each host, and the layer has the shape of the solvers of
`Model/Solvers`. -/
def Serves {I' Q' β T : Type} {R' : Q' → Type} (L : Layer Unit (Move.Reply (G := G)) Win I' R' β) (o' : Q' → Bool)
    (F : Adversary G Win → I' → Prog Q' R' β) (data : L.σ → T) (fits : T → Prop) : Prop :=
  (∀ A i, Same (L.run A i) (F A i)) ∧ Shape L o' L.run data fits
/-- A session has at most 256 parties, the two simulators have one distribution for each adversary, and so have the four
solvers over them. -/
def Claims : Prop := ∀ G : Setup, G.Ok → (∀ t : Task G, t.Ok → #(partiesOf t) ≤ 256) ∧
  (∀ A, Same ((simulator G).run A ()) ((MoulinHelped.simulator G).run A ())) ∧ ∀ κ, let C := G.caps
  (∀ all, Serves (forging G all κ) (fun _ => true) (fun A => forger C (KeyOnly.inner G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
    Serves (finding G all κ) (fun _ => true) (fun A => finder C (KeyOnly.inner G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)) ∧
  Serves (deciding G κ) (fun _ => false) (fun A => (toMLWE C).run (Clean.inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ∧
  Serves (solving G κ) (fun _ => true) (fun A => (toSelfTarget C).run (Clean.inner G κ A))
    (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2)
end MoulinHelped.LightSimulator
