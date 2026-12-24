import Aggregate.Circuit.Statement.Fidelity.FoldMeaning
import Aggregate.Unregistered.Statement.Games.Fold
/-! # The fold of claims for unregistered keys as a chain of hash inputs

This module treats the fold of 6 k claims that the outer circuit runs in the form for unregistered keys (section 6 of specs/unregistered-keys.md, with section 8
of specs/aggregate-proof-system.md). It defines `Carries`, which matches a chain of
hash inputs with the rounds of the circuit's transcript. It then states `CellsStmt`: the circuit's run has the rounds
of the fold, and a chain that carries them gives the accumulator's point and the fold's last test. -/
open Compressed

open Finset Classical

namespace Aggregate.Iop.Fidelity.Fold.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle
open Aggregate.Iop.FoldGame.Any (Reader state)

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E) {T : Sorts} (F : Reader T E) (D : DB (Cell T) T.Val)

/-- `Carries` relates a chain of hash inputs to a list of rounds, newest first, where a round `c` pairs its words `c.1`
with its output words `c.2`. Constructor `first` matches a chain of one input with one round: any value that `D` holds
at `.start st` must draw, under `F.draw`, the element made of output words 0 to 3. Constructor `next` adds the input
`.step k m` and a round `c` to a matched chain whose last input has a value in `D`: `F.pair m` must be the two
elements made of the first four words of `c.1` and of the rest, and any value at the new input must draw the element
made of output words 0 to 3. -/
inductive Carries : Chain T → List (List K × (Fin 224 → K)) → Prop
  | first (st c) : (∀ u, D (.start st) = some u → F.draw u = el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) →
      Carries (.first st) [c]
  | next {ch older} (k m c) : Carries ch older → (D ch.last).isSome →
      F.pair m = (el X φ (c.1.take 4), el X φ (c.1.drop 4)) →
      (∀ u, D (.step k m) = some u → F.draw u = el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) →
      Carries (.next ch k m) (c :: older)

/-- Assume `Folds`: `m` is the circuit's run of the fold on the claims `f.P`, `f.v`, with `salt`, `lv`, the words `kk` and
the output `out`. The first claim is that the oldest round of `m.ended` absorbs the word 6 k and `kk`, 16 words a
call, and then the runs of some `ls` that spells the claims in words. The other rounds of `m.ended` are as many as the
entries of `order f.MU f.M f.Cz`, and each is one call of eight words. The second claim takes any reader `F`, table
`D` and chain `ch` such that `ch` carries the rounds of `m.ended`, run from the initial state `ivFs X salt (lv + 1)`,
and says that `ch.round` is the length of `order f.MU f.M f.Cz`. It also says that, for any value `u` that `D` holds
at the last input and the fold's state `s` after the draw from `u`, the point `out.1` is `s.Q` and `out.2` times
`weight f.S s.γ f.P s.Q` is `s.claim`, which is the fold's last test. -/
def CellsStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Field R] [Field E] [Fintype E] [Algebra K R] [Algebra K E]
    (X : Model K R) (φ : R →ₐ[K] E) (T : Sorts) (f : FoldGame.Any.Fold T E) (salt : ℕ → K) (lv : K) (kk : List K)
    (out : (Fin (f.MU + f.M + 6) → E) × E) (m : Mach K),
    Folds X φ f.MU f.M f.Cz f.S salt lv kk f.P f.v out m →
    (∃ ls rs, Spelled X φ f.P f.v ls ∧ rs.length = (order f.MU f.M f.Cz).length ∧
      (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧ m.ended = rs ++
        [(chunks 16 (kk.length + 1) (X.wd (6 * f.k) :: kk) ++ pieces ls).reverse]) ∧
    ∀ (F : Reader T E) (D : DB (Cell T) T.Val) (ch : Chain T),
      Carries X φ F D ch (cells X (ivFs X salt (lv + 1)) m.ended).reverse →
      ch.round = (order f.MU f.M f.Cz).length ∧ ∀ u, D ch.last = some u →
        let s := state F f ch (ch.vals D) (F.draw u)
        out.1 = s.Q ∧ out.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim

end Aggregate.Iop.Fidelity.Fold.Any
