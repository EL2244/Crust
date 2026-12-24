import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Statement
import MoulinMajority.Sealed.OnBytes.Chosen.OwnKey.Statement
/-! # Key runs on bytes with a KEM that all can run: approvals excuse a message under their own public key alone

The claims of `Sealed/Keys/RealKem/OwnKey`, whose notes hold here but for those on resharing and its figures, for the scheme and the terms of `RealKem/Statement`. The goal costs 2^-329 more for each run and
2^-146 more for each key that the caps allow. `Chosen/Witness/WonStatement` has a run on bytes that wins this goal. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.RealKem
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
end MoulinMajority.Sealed.OnBytes.Chosen.RealKem
