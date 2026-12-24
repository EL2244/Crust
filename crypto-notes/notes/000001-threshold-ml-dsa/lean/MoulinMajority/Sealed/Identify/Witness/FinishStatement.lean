import MoulinMajority.Sealed.Identify.Opens
import MoulinMajority.Sealed.Witness
/-! # The event of Identify/Opens can be met

The network of Sealed/Witness carries a plain batch and an online phase under the layer, and names the phase with the lists that it read.
With a chance above 0 the phase is finished within the budget, its attempt is taken and short, the response is the true one and Verify
accepts. A control shows that the first clause of TrueResponse can fail without the fit of the list of round 6: if the named polynomial of
this list is free, the response is false with a chance above 0. There is no control on the second clause, on Passed or on the other lists.

Limits. The proofs choose the oracles and draws, so they bound no chance from below, beyond 0. No party is corrupt. The run of the proofs
is the degenerate one of Sealed/Witness: three parties, a constant hash H, and 0 for the matrix, the key, the nonce modulo q, the public
part and the opened response. So each short response is valid there. The network is given the transcript at the start of the phase and
the public outputs of the batch. Its calls and steps are not counted, and the caps of Room are not met by this run, whose caps
leave room for one step. Witness.premises_met meets them apart. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (types Shares startsBatch)
open MoulinMajority.Correct (Short offset fails)
variable {G : Setup} {V : Type}

/-- A batch of all machines and a phase on attempt 0. The network names the lists of rounds 2, 5 and 6 and the polynomials through them. It
adds shift to each coefficient of the last one. -/
def naming (D : Form G V) (dec : Bytes → Inner G) (key : KeyInfo) (K N : ℕ) (extra : ℕ → Broadcast G) (r : Request (types G V))
    (d : Transcript G) (told : ℕ → Option (ℕ → Fp)) (shift : Vals) : Net D (Named G) := do
  let t : Task G := .batch univ key K
  let (th, u, h) ← greet D t
  let x ← relays D dec t extra (N - 1) 1 (th, ← toAll D 0 fun _ => .first u fun _ => h)
  let _ ← relay D dec t true {} x >>= relay D dec t false {}
  let _ ← each G.n fun i => Sealed.tell D i 1 (.inl (.sign r))
  let w₂ ← toAll D 0 (fun _ => .sign 0 r) >>= pass D t false
  let w₅ ← pass D t true w₂ >>= pass D t false >>= pass D t false
  let w₆ ← pass D t false w₅
  let line (l : Party G → Vals) := (fit G.point t.parties t.f l).getD 0
  let lw (i : Party G) := (w₂ i).body.toCoordinator; let lb (i : Party G) := (w₅ i).body.entry i; let lz (i : Party G) := (w₆ i).body.toCoordinator
  pure (fun _ => (0, 0), ⟨0, key, d, 0, told, lw, lb, lz, line lw, line lb, fun n => line lz n + shift, 0⟩)
/-- The chance of a last step on the named phase, as in misleads with a judge that names the output of the network alone. -/
def ends (D : Form G V) (A : Threshold.Adversary (layered D) (Named G))
    (last : Named G → Log (layered D) → (Party G → Shares G) → (Party G → Desk G V) → Box.X Bool) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt
  (fun x g => (· = true) <$> (last x g.log (fun i => (g.state i).1.1) fun i => (g.state i).2).via fun z => .ask (.inl z) .ret) A
/-- The phase can be finished within the budget, with a taken and short attempt, the true response and a valid signature. -/
def Finishes : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (key : KeyInfo) (N : ℕ) (extra : _) (r : _) (d : _) (told : _), G.Ok ∧ G.corrupt = ∅ ∧
  Law.Calls startsBatch D.driver 0 ∧ Reported D ∧ 0 < ends D (fun _ => naming D dec key 4 N extra r d told 0) fun x w st q =>
    fails x.2 (fun _ A _ _ o => Finished x.2 w.pub.1 q x.1 A o ∧ Budget w) (fun _ A _ o p σ ok => ¬ (ok ∧ ∃ s, Through st A x.2.key s ∧
      σ.z = (x.2.y o).1 + offset p.k + scale p.c (modq s.1) ∧ Short A s (x.2.y o) p σ)) GameState.init
/-- If the event asks only that some polynomial fits the list of round 6, the response can be false. -/
def NeedsFit : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : _) (key : KeyInfo) (N : ℕ) (extra : _) (r : _) (d : _) (told : _) (shift : Vals), G.Ok ∧
  G.corrupt = ∅ ∧ Law.Calls startsBatch D.driver 0 ∧ Reported D ∧ 0 < ends D (fun _ => naming D dec key 4 N extra r d told shift) fun x w st q =>
    fails x.2 (fun _ A _ _ o => (∃ cz, Finished { x.2 with cz := cz } w.pub.1 q x.1 A o) ∧ Budget w) (fun _ A _ => TrueResponse x.2 st A) GameState.init
end MoulinMajority.Sealed.Identify
