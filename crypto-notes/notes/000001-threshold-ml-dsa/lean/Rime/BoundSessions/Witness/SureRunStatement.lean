import Rime.BoundSessions.Witness.SureSpec
import Rime.BoundSessions.Witness.RecordStatement
/-! # Bound sessions: honest key generation with primitives that may fail

Ceremony takes Kind, which only toy primitives are shown to meet: a signer with a cap and ML-KEM fail on some inputs. The
claims here ask only that the primitives work at the digests, coins and seeds in the record of the run. They do not
bound the chance of a stop or of such a failure. -/
open Common Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Recorded
open Rime.Recorded (noted)
variable {ρ : Row} {W : World ρ.n}

/-- Returned signatures verify, and generated keys of the KEM are valid. -/
structure Correct (W : World ρ.n) : Prop where (sound : Rime.Model.Sound W) (valid : ∀ d, W.kem.valid (W.kem.gen d).1)
/-- On each table of the typed oracles, with no checks on zero outputs and a description that lists the parties' own keys, a
run at whose values the primitives work ends with one group and agreed shares, or stops at a failed draw or key check. -/
def CeremonyInRun : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Correct W → ∀ (τ : (z : Ora (signer ρ W)) → z.Ans) e p seed,
  (∀ i, p.keys i = (W.identity.gen (τ (.h (.identity (seed i))))).1) →
  ∀ o ∈ (fixed τ (noted (ceremony ⟨false, e⟩ p seed).run)).support, WorksAt o.2 →
  o.1 = .error true ∨ ∃ m g, o.1 = .ok m ∧ (∀ i, (m.got i).1 = g) ∧ g.A = τ (.a g.rho) ∧ Agreed g m.E fun i => (m.got i).2
/-- The primitives work at the digest 0, the coins 0 and the seed 0, and for some keys and labels, one for each piece, F
gives pieces that are kept and whose shares pass the key check. -/
structure AtOneInput (W : World ρ.n) : Prop where
  zero : WorksAt (T := signer ρ W) []
  pieces : ∃ (key : PieceSet (setting ρ W) → Key) (lab : PieceSet (setting ρ W) → Dig) (E : PieceSet (setting ρ W) → Pair),
    (∀ C, ρ.dist.draw (W.prf.use (key C) (.piece (lab C))) = some (E C) ∧ (ρ.t < ρ.n ∨ (setting ρ W).redraw (scaled (E C)))) ∧
    ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)
/-- For such primitives some table of values that the oracles can give derives each identity key from the party's seed, and
at this table each run meets the premise of CeremonyInRun and ends with no stop. -/
def Completes : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Correct W → AtOneInput W →
  ∃ τ : (z : Ora (signer ρ W)) → z.Ans, (∀ z, τ z ∈ z.law.support) ∧ (∀ s, τ (.h (.identity s)) = s) ∧ ∀ e p seed,
  (∀ i, p.keys i = (W.identity.gen (seed i)).1) →
  ∀ o ∈ (fixed τ (noted (ceremony ⟨false, e⟩ p seed).run)).support, WorksAt o.2 ∧ ∃ m, o.1 = .ok m
/-- The claims together. -/
def InRun : Prop := CeremonyInRun ∧ Completes
end Rime.BoundSessions.Model.Honest
