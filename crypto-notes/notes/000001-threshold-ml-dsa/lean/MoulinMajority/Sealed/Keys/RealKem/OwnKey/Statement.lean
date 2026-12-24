import MoulinMajority.Sealed.Keys.RealKem.Algorithm.Statement
import MoulinMajority.Sealed.Keys.OwnKey.Statement
/-! # Key runs with a KEM that all can run: approvals excuse a message under their own public key alone

The goal is that of `Keys/OwnKey`: an approval excuses a message only under a stored sharing with the same number of key generation, the same seed ρ and the same full vector t. The scheme, the premises and the terms are
those of `RealKem/Statement`, and all its limits, prices and floors hold here. Two stored sharings with one number and two public keys are torn in the game below, so the goal costs the bound of
`RealKem/Statement` plus 2^-329 for each run and 2^-146 for each key that the caps allow. The terms of the layer and of the KEM stand once, with the two advantages taken for this goal. The forger is
the same, so `ForgerInBound` names its circuit. The test of the goal verifies and scans the log (by reading) and makes at most five calls, so `SolversInBound` and `SingleInBound` name the circuits of the solvers.
Beside the term for ML-DSA-65, at 256 machines, 2^54 steps, 2^31 starts, 2^23 keys and 2^128 classical calls, the other terms are about 2^-110, and the two
advantages lead with about 2^-96 by a search for coins and 2^-84.3 at the lattice estimate in gates (by hand). The premises cap
the keys at 2^23, so this goal has no form without a cap, and about 2^24 steps end the claim. With two terms for collisions, the quantum bound is also empty once classical calls times the
square of quantum calls reach about 2^508, or from about 2^169.5 classical calls.

The same public key is not the same committee. A resharing needs no approval in the model, so approvals of any committee to which the network moved the key excuse a message that no member of the
first committee approved. One honest party that stores is enough, those that approve need hold no share, and an old committee excuses for good, where the specification asks for approvals of a move.
`WonHere` takes the forgery of `RealKem/Witness`, with its limits: all parties are honest, the key is 0, and the set-up meets the premises for one step at most. Nobody approved its message, so it does not read the clause on public keys. No witness signs under this goal, and no run
that separates the two goals is given. -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup}

/-- The chance of a forgery on a message that no signing set approved under the same key generation and the same public key. -/
def forgeryHere (K : MoulinMajority.Kem) (W : Wire G) (A : Threshold.Adversary (real K W) Claim) : ℝ := reach K W forgedHere A
/-- The stricter goal is won at least as often. -/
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
/-- The test of this goal makes at most five calls, so the claims on the circuits of the solvers hold for it. -/
def ShortTest : Prop := ∀ (G : Setup) (W : Wire G) a (g : Config (layered W)), Law.Calls (fun _ => true) (forgedHere a g) 5
/-- The goal can be won. -/
def WonHere : Prop := ∃ (K : MoulinMajority.Kem) (G : Setup) (W : Wire G) (A : _), Sized K ∧ K.fail = 0 ∧ G.Ok ∧ G.corrupt = ∅ ∧ 0 < forgeryHere K W A
end MoulinMajority.Sealed.Keys.RealKem
