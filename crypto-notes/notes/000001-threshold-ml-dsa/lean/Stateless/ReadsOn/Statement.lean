import Stateless.Steps.Statement.Game
import Fips204.ReadsOn.Statement
/-! # The stateless signer, where the last verifier reads on

The parties read SampleInBall on 256 bytes of X and go on with a lighter challenge if these run out.
The verifier of the forgery reads on (`whole` in `Fips204/ReadsOn`). The bound then holds up to the chance that the run
ends with a commitment hash whose answer is short. -/
noncomputable section
namespace Stateless.Steps.ReadsOn
open Classical Finset Function Common _root_.ReadsOn
open Fips204 (Xof)
open Nunatak (NoncePiece)
open Stateless.Sessions (Index TagKey Pieces label keyTags IsSignature)
variable {P : Setup} (H H' : Bytes → Out) (X : Xof) (expandA : Rho → Mat) (J : Party) (B : Forger P)

set_option synthInstance.maxSize 2048 in
/-- `gameOn` up to its last test: the key, message and signature of the output, and whether the output is new. -/
def run : (World.plain H expandA).Prog ((PK × Bytes × Sig) × Prop) := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s; let pk := PK.of a t
  let (n, held, x) ← sample (B.first (a, t))
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let ((m, σ), z) ← aside (Own.law P) ((B.rest x fun W => keyTags (κ J W) (key W)).serve
    (host H a.2 pk J (Hook.real H a.2 pk t J held key F κ)) ⟨∅, ∅, ∅⟩)
  pure ((pk, m, σ), ¬ z.Approved (label (muOf H pk m)) ∨ m ∉ z.asked ∨ ¬ IsSignature H a.2 s J F (muOf H pk m) σ)
/-- The chance of a win with the parties at H and the last verifier at H'. An output is new unless it is the signature that the parties give. -/
def winsAt : ℝ := (World.plain H expandA).Pr do
  let ((pk, m, σ), new) ← run H expandA J B
  pure ((← accepts (fun x => pure (H' x)) 55 pk m σ) ∧ new)
/-- The chance that key, message and signature at the end of the run meet C. -/
def ends (C : PK × Bytes × Sig → Prop) : ℝ := (World.plain H expandA).Pr ((fun o => C o.1) <$> run H expandA J B)
/-- The chance that the run ends with a commitment hash whose answer is short. -/
def finds : ℝ := ends X.out expandA J B fun o => RunsOut X.out o.2.2.ct
/-- With one hash this is the design's game with no cap, and reading on costs `finds`. -/
def Step : Prop := ∀ (P : Setup) (expandA : Rho → Mat) (J : Party) (B : Forger P),
  let chance (H) := (World.plain H expandA).Pr (uncapped H expandA J B)
  (∀ H, winsAt H H expandA J B = chance H) ∧ ∀ X : Xof, winsAt X.out (whole X) expandA J B ≤ chance X.out + finds X expandA J B
/-- The bound of `Steps.UniqueAll65`. -/
def Lead : Prop := ∀ (P : Setup) (X : Xof) (expandA : Rho → Mat) (J : Party) (c n L : ℕ) (B : Forger P), B.Within c n → 6 ≤ L →
  winsAt X.out (whole X) expandA J B ≤
    Listed.bound65 X.out expandA J (2 ^ 20 * n) (Sessions.toListed X.out J (toSessions X.out J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 +
      loss P c n + finds X expandA J B
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H'. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ (P : Setup) (X : Xof) (expandA : Rho → Mat) (J : Party) (B : Forger P),
  (∀ H', winsAt X.out H' expandA J B ≤ ends X.out expandA J B fun o => fixed H' (accepts call 55 o.1 o.2.1 o.2.2) = PMF.pure True) ∧
  ((∀ x, ¬ RunsOut X.out x) → finds X expandA J B = 0)
end Stateless.Steps.ReadsOn
