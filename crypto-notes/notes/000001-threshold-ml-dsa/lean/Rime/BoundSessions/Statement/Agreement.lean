import Rime.BoundSessions.Proof.Agreement.KeySpec
import Rime.BoundSessions.Statement.Inner
/-! # Bound sessions: agreement in the inner game

The inner game with key generation, won if Check accepts the recovery data and the records of that key meet Apart. The
bound is that of key generation at (N + 2) / 2^256 in each run, and it does not show what the test of tags adds beside
the gates. Its terms are in Rime.BoundSessions.Proof.Agreement.KeyPlan. They end at two games that are not the
standard ones: identity keys in the game with named rnd, which asks more than EUF-CMA, and a distinguisher for ML-KEM
that draws one seed for each run first, up to 2^256 seeds. The distinguishers for ML-KEM and F test Apart in place of
a forgery. Not claimed: the step to EUF-CMA, rows and counts of calls of these reductions, forms with numbers, the
games on bytes, a run that reaches Apart, that a dealer's opening stays shut, and copies or repeated fresh bytes. -/
noncomputable section
namespace Rime.BoundSessions.Agreement
open Classical Finset Shared.Games Common
open Rime.Keygen (Pos)
/-- The inner game, with Apart in place of a forgery. -/
def played {G : Setting} (T : Signer G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { BoundSessions.game T .weak with last := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g => pure (decide (Sessions.Apart G (under s.log g.gid))) }
/-- The probability of Apart is at most the terms of key generation at (N + 2) / 2^256. -/
def Agrees : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld, Bound.Fit C' ld →
  ∀ A (v : Gains) N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → (played (Masked.signer ρ W)).chance A ≤
    Keygen.solvers.terms (Masked.signer ρ W) .apart C' ld (Share.work ρ) A v N fun _ => (N + 2 : ℕ) / 2 ^ 256
end Rime.BoundSessions.Agreement
