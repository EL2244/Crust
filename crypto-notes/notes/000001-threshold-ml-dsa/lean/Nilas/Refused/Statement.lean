import Nilas.Statement.Scheme
import Common.Threshold.Refused.Statement
/-! # Nilas in the common game: the bound when a refused command to reshare counts for nothing

Nilas has no resharing, and each machine answers a command to move a key by saying nothing. The common game logs such a
command, and it can make the key count as lost in the notions counted at approval (one command at level 0). Here these notions are read on
the log without such commands (Common/Threshold/Refused). The bound is that of LevelsAtRows, for the adversary behind the
sieve, which answers these commands itself. The model is free, so the claim asks that its rules forbid no more on the
shorter log, and it has a meaning for cheap rules alone, since the sieve evaluates them for each message.

The forecast is always true, so it costs nothing. Nothing is left of the loss by commands: by Plain, at the end of each
play a key is protected exactly if it was born and the model bears the corrupt parties of its committee.

As written the sieve reads its log at each message, about M ^ 2 / 2 entries for M messages. Counters and a table of runs make
this one look-up beside the model's rule,
and the reductions below run the same test on a log of their own. It keeps each count of moves (Refused.counts).
The premise on rules leaves out models on a relay (Model.over), whose rule reads started runs. The win short, bounded in
AtRows at the adversary itself for each model, does not have this loss, and AtItself carries it to these notions with no sieve. The quantum forms are not restated here. -/
noncomputable section
namespace Nilas.Shared.Refused
open Common ShortLived Classical Function
/-- **At the rows, at each level counted at approval.** -/
def LevelsAtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U : ℕ) (M : Threshold.Model (scheme (rowParams w T) (stock L) n))
  (C : Finset (Fin n)) (A : Forger (rowParams w T) (stock L) n (Threshold.Forgery (types (stock L) n))),
  (∀ v i run x, M.allows v i run x → M.allows (v.heeded .nothing) i run x) →
  (∀ v i, M.corruptible v i → M.corruptible (v.heeded .nothing) i) →
  (∀ c B, M.tolerates c B → B.card < c.T) → Moved (single A) qS U 1 → (∀ i, (single A i).Calls Threshold.Move.isOracle q) →
  calls (rowParams w T) n (q + (T + 2) * (qS + C.card)) (qS + C.card) 1 (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  let 𝒜 := toGame (early M C) (seizing C (single ((M.sieve { no := .nothing } C).run A)))
  ((scheme (rowParams w T) (stock L) n).NeverReshares .nothing ∧ M.Foretold { no := .nothing } C) ∧
  ∀ l, M.adv (.random Point.law) C ((M.unapproved l).heeded .nothing) A ≤
    outer w T L n 𝒜 1 + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203 + 1 / 2 ^ 257
/-- **At the adversary itself**, with no sieve and no premise on rules: level 4 in each model, and each level in each model that
bears fewer than T corrupt parties, models on a relay among them. The reduction evaluates the rules, as in LevelsAtRows. -/
def AtItself : Prop := ∀ w ∈ rows, ∀ (T L n q qS U : ℕ) (M : Threshold.Model (scheme (rowParams w T) (stock L) n))
  (C : Finset (Fin n)) (A : Forger (rowParams w T) (stock L) n (Threshold.Forgery (types (stock L) n))),
  Moved (single A) qS U 1 → (∀ i, (single A i).Calls Threshold.Move.isOracle q) →
  calls (rowParams w T) n (q + (T + 2) * (qS + C.card)) (qS + C.card) 1 (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  let 𝒜 := toGame (early M C) (seizing C (single A))
  ∀ l, (l = 4 ∨ ∀ c B, M.tolerates c B → B.card < c.T) → M.adv (.random Point.law) C ((M.unapproved l).heeded .nothing) A ≤
    outer w T L n 𝒜 1 + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203 + 1 / 2 ^ 257
end Nilas.Shared.Refused
