import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.OwnKey.Statement
/-! # Key runs of the process with a KEM that all can run: approvals excuse a message under their own public key alone

The claims of `Sealed/Keys/RealKem/OwnKey`, for the scheme and the terms of `RealKem/Statement`. Replies come as bytes, and starts and the points of the oracle are typed. `ChosenMoves/Statement` carries the two bounds to bytes.
The goal costs 2^-329 more for each run and 2^-146 more for each key that the caps allow. The notes of `Sealed/Keys/RealKem/OwnKey` hold here, but for the one on its witness and these exceptions.

*The goal.* A win counts only within the budget and the caps, if each input came as bytes, and if each new party started on a public part that an honest party had stored under the name in the task. No machine tests
this, and a new party here tests nothing of the key, so for a moved key the same public key is a premise. One other start ends the goal for all keys. The specification refuses such a start on an operator's approval, which rests on a key file.
No claim at this level derives this trust from key files. A request with the report of the batch as a fourth part opens a phase on each approved message here, and the game on bytes adds the test of its hash.

*Circuits.* The notes on circuits do not hold. No circuit is named for the reduction or the solvers of this game alone, and no claim counts their own calls around a shadow. `ChosenMoves/Algorithm` names circuits behind the relay,
so the quantum claim to cite is `UnforgeableHereQuantum` of `ChosenMoves/Statement`.

*Work.* The forger draws streams conditioned on a dither that the game has shown, with no sampler joined (2^98 steps at the cap, by `Sealed/Keys/Algorithm`). The solvers end by deciding the goal, which by reading is a scan of the log. Neither cost is counted.

*Figures* are in `RealKem/Statement`. `RealKem/OwnKey/WonStatement` has a run that wins this goal after key generation, outside the premises on counts, and `Witness/StoresStatement` a run on bytes that moves a key. `Witness/WonStatement` wins this goal on bytes after a move. No run is given
that separates the two goals. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup}

/-- The chance of a forgery on a message that no signing set approved under the same key generation and the same public key, within the budget, the caps and
the trust, or of a ciphertext with two secrets. -/
def forgeryHere (K : MoulinMajority.Kem) (W : Wire G) (A : Threshold.Adversary (real K W) Claim) : ℝ := reach K W forgedHere A
/-- This goal excuses less, so it is won at least as often. -/
def Stricter : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) A, G.Ok → forgery K W A ≤ forgeryHere K W A
/-- Against a classical adversary with n calls. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) n M S A, Sized K → Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Paced A M S → let c := n + own G M
  forgeryHere K W A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) + fixedPoint c (moves M)) + collision c (moves M) +
    (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted n) G (own G M) M + kemTerm K W forgedHere M S A
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) n d h M S (A : Attacker K W Claim), Sized K →
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (forgeryHere K W A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c M)
    (addedTerm' v G c M + kemTerm K W forgedHere M S A.shadow)
/-- Such a forgery with at most e forked parties in each session, where f + e is below the threshold, lies within the budget. -/
def BorneHere : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (e : ℕ → ℕ) A, G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  reach K W (fun (f : Claim) g => do
    pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      forgeryHere K W A
/-- The test of this goal makes at most five calls, which is the premise on the goal in the claims of ChosenMoves/Algorithm on the solvers behind the relay. -/
def ShortTest : Prop := ∀ (G : Setup) (W : Wire G) a (g : Config (layered W)), Law.Calls (fun _ => true) (forgedHere a g) 5
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
