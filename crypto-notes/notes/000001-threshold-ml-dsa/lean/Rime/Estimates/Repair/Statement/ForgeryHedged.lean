import Rime.Estimates.Repair.Statement.ForgeryClosed
import Rime.Estimates.Repair.Statement.IdentityClaims
import Rime.Estimates.Repair.Statement.IdentityClosed
/-! # Keys from seeds and repair: the forgery game under EUF-CMA of the hedged signer

The game draws the randomness of each acknowledgement and has no other use of an honest identity key outside key
generation. So the bounds under EUF-CMA of the hedged identity signer hold with no premise on the adversary. δ bounds
the chance that this signer gives up, which is a premise on the scheme, and d is the signature that a forger returns
when it has none. -/
open Rime.Estimates.Bound Rime.Estimates.Repair.Identity
noncomputable section
namespace Rime.Estimates.Repair.Model.Hedged
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Bound (Choice Fit)
open Rime.Estimates.Keygen (Pos)
open Rime.Model.Identity (Rarely)
variable {ρ : Row} {W : World ρ.n}
/-- The adversaries of the inner games never choose the randomness of an identity signature. -/
def Faced : Prop := ∀ (ρ : Row) (W : World ρ.n), (∀ A : Player (typed (signer ρ W)), Hedged (inTyped A)) ∧
  ∀ (C : Whole.Coding (signer ρ W)) (A : Player (both C)), HedgedBoth (inBoth A)
/-- The sum of the right sides on both hashes over the honest parties. -/
def onFewest [Caps] (p : Wide.Route) (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (c : Win)
    {w : Encoding.Wire (setting ρ W)} (A : Player (both (code w))) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, Identity.onBoth (W := counting W h) δ d C' ld y c p (inBoth (moved h A)) v (2 * N)
variable (p : ∀ [Caps], Wide.Route)
/-- The frame of the bounds on typed oracles and on both hashes, for adversaries and gains that meet P and for at most N
moves. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachFlags fun _ W C' ld y => ∀ δ d (k : Counts) c (v : Gains) N, Rarely W.identity δ → k.Under W → letI := k.caps
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (typed _) k False c A ≤ Identity.onTyped δ d C' ld y c (p).toRoute (inTyped A) v (2 * N)) ∧
    ∀ w, Wired w → ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (both (code w)) k False c A ≤ Identity.onBoth δ d C' ld y c p (inBoth A) v (2 * N) ∧
      chance (both (code w)) k True c A ≤ onFewest p δ d C' ld y c A v N
/-- The bounds for any gains that cover the adversary's oracle calls. -/
def Bound : Prop := Each p fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for classical adversaries that make at most q oracle calls. -/
def Counted : Prop := Each p fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for quantum adversaries with q queries in d layers and h classical calls. -/
def Quantum : Prop := Each p fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The number (17 + 22 g) δ against quantum adversaries on typed oracles, if the identity signer gives up with a chance
of at most δ / 2^126. It stands at 2^92 moves and under 2^91 offers, so EUF-CMA is read at up to 2^93 + 6 signatures.
The limits of Statement.Runs hold. -/
def Sized : Prop := ∀ (δ : ℝ) (g : ℕ), 1 / 2 ^ 73 ≤ δ → 1 ≤ g →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld (k : Counts) (A : QuantumAdversary (typed (signer ρ W))) q d h N s, letI := k.caps
  Fit C' ld → k.Under W → Runs.Capped W g → Bound.Moved → Bound.Within q d h (2 * N) → A.Caps Sum.isLeft 1 q d h →
  Sends Sum.isLeft A.shadow N → Rarely W.identity (δ / 2 ^ 126) → ∀ c, Hard (p).toRoute C' ld c s (inTyped A.shadow) (δ / 2 ^ 29) δ →
    chance (typed _) k False c A.shadow ≤ (17 + 22 * g) * δ
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Sized p
/-- The classical bound in closed form on both hashes, for at most q hash calls and N moves. In the first part qG bounds
the runs of some honest party, and the right side is a sum over the honest parties. In the second it bounds the runs
of the party h of the world. -/
def ClosedForm : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld (k : Counts), letI := k.caps
  Fit C' ld → Closed.Capped W → k.Under W → ∀ δ d c q N w (A : Player (both (code w))) ε, Rarely W.identity δ → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → Model.Closed.eps (Closed.size ρ q (2 * N)) ≤ ε →
    (∀ a : Fin ρ.n → Closed.Advantages, (∀ h ∉ W.C, Identity.Covers (W := counting W h) d C' ld c (inner h A) ε (a h)) →
      chance _ k True c A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W c ε (a h) + added ρ W (2 * N) δ ε)) ∧
    ∀ a, Identity.Covers d C' ld c (Reductions.direct (inBoth A)) ε a →
      chance _ k False c A ≤ Closed.side ρ W c ε a + added ρ W (2 * N) δ ε
/-- The bounds for both ways through key generation, and the closed form. -/
def Claims : Prop := Faced ∧ Through Wide.tested ∧ Through Wide.digested ∧ ClosedForm
end Rime.Estimates.Repair.Model.Hedged
