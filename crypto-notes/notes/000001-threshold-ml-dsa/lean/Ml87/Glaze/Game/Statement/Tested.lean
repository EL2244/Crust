import Ml87.Glaze.Game.Statement.Untested
-- A copy of `Glaze.Game.Statement.Tested` at the constants of ML-DSA-87.
/-! # Glaze over the ideal check: the same network against all rules

The network and the least squares of `Statement/Untested` now meet `scheme` itself. With true scores (`ask`) this is the twin of the control on the window,
and with a false score (`lie`) the twin of the control on proofs. The honest member answers only where the true sum lies in the window, or within the slack of its start. The estimate then
falls next to a vector that the other pieces and all estimates fix, which the proof of `ToKeyOnly` hands to the forger, and it misses `s₁`. At `T < N` the network did
not hold all estimates, so it learns this vector, up to rounding, under all rules. `ReuseRefused` and `ReuseMissed` are the twin of the control on single use.
These claims rest on no lattice problem, and they speak of this one network, on the eight rows with `T' = T` and for a set that reads the row `ρ` of the key.

**What the estimate shows.** On the three rows with `T = N` the estimate is the handed vector itself (`IdleExact`). On the five rows with `T < N` this vector has fractions, and the
claims put the estimate on one of the two integers next to it. One of them is the coefficient of `s₁` wherever the rest is under one in size, which is about half of the places (48% to 52%
by row for the named dealer, computed). No claim says which of the two the estimate takes. So at `T < N` it stays open how much the estimate shows of `s₁`, and the misses exclude only the recovery of all of `s₁`.

**Counts of pools.** `LandsOnHanded` and `KeyMissed` read the share of admissible challenges through `steers`, and so do `LiarLands` and `LiarMisses`. At each share the first two are silent
under `2⁵¹` pools and the last two under `2⁵⁶`. By `SteersOften` they hold from `2⁵⁷` and `2⁶²` pools on, where `KeyShown` holds too and which `Playable` reaches.
At the measured share of 0.198 the counts are `2⁵²` and `2⁵⁷`. `LiarRare` is void from 323 pools at 5 of 5, and from `2¹⁵` on each row. So controls and twins meet
from `2⁵⁷` pools for the truthful network and from `2⁶²` for the lying one. At fewer pools, apart from the few of `LiarRare`, only the bound on forgery says that the network
misses the key (`KeySecret`), and it rests on lattice problems. -/
noncomputable section
namespace Glaze.Game.Untested
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (P : Probe Γ)

/-- All rules. -/
abbrev strict : Duties := ⟨True, True, True⟩
/-- The key less the rest of the honest member, on the first part. -/
def Probe.handed (d : Deal Γ.ρ) : Common.Vec 7 ℝ := (real d.secret - realRest Γ d P.S P.i).1
/-- **With all estimates fixed, the piece that the corrupt parties lack does not enter this vector.** -/
def ReadsNoPiece : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) d (U : PieceSet Γ.ρ) v, Γ.ρ ∈ rows → P.Fits Qa Qs → U.1 = P.C →
  P.handed ⟨update d.piece U v, d.estimate⟩ = P.handed d
/-- **The rest is not small.** A coefficient of its first part passes one, so its first part is not zero. The widths are small, and one coefficient may stay
within one with a chance up to 25/28. The 1,792 coefficients together give the bound, which the claims on a missed key inherit. -/
def RestPasses : Prop := ∀ (Γ : Setting) Qa Qs (P : Probe Γ) r, Γ.ρ ∈ rows → P.Fits Qa Qs → Γ.Δ.Sound r →
  ((given (deal Γ.ρ) Γ.Δ.pass).toOuterMeasure {d | ∀ k, |(realRest Γ d P.S P.i).1 k| ≤ 1}).toReal ≤ r / 2 ^ 290
/-- The value lies within less than one of that vector at each place. -/
def Probe.Idle (g : Config (strict.scheme Γ)) (s : Common.Vec 7 ℤ) : Prop :=
  ∃ d : Deal Γ.ρ, (∀ l, (g.state l).2.2.key = d.heldBy l) ∧ ∀ k, |s k - P.handed d k| < 1
/-- **At `T = N` such a value is the handed vector itself**, since this vector lies on the integers. -/
def IdleExact : Prop := ∀ (Γ : Setting) (P : Probe Γ) g s, Γ.ρ.T = Γ.ρ.N → P.Idle g s →
  ∃ d : Deal Γ.ρ, (∀ l, (g.state l).2.2.key = d.heldBy l) ∧ ∀ k, s k = P.handed d k
/-- A claim for each network within the caps, rotation near Haar and sound dealer. -/
def EachStrict (claim : ∀ (Γ : Setting) (_ : Model (strict.scheme Γ)) (_ : Probe Γ) (_ : ℝ), Prop) : Prop :=
  ∀ Γ Qa Qs (P : Probe Γ) r, Γ.ρ ∈ rows → P.Fits Qa Qs → Γ.R.NearHaar → Γ.Δ.Sound r → Qs ≤ 2 ^ 64 → claim Γ (strict.model Γ Qa Qs) P r
/-- **Varied answers give the handed vector**, rounded up or down at `T < N`, on random oracles and on each table. -/
def VariedIdle : Prop := EachStrict fun _ M P r => AllTables fun E =>
  M.adv E P.C (fun l g => pure (Varied l ∧ ¬ P.Idle g (leastSquares l))) (P.network strict (P.ask strict)) ≤ 2⁻¹ ^ 60 + r / 2 ^ 700
/-- **The estimate falls on the handed vector**, rounded up or down at `T < N`. -/
def LandsOnHanded : Prop := EachStrict fun Γ M P r => 2 ^ 51 ≤ P.ids.length * steers →
  1 - 2⁻¹ ^ 59 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (fun l g => pure (P.Idle g (leastSquares l))) (P.network strict (P.ask strict))
/-- **The network of `KeyShown` misses the key**, at one place or more. -/
def KeyMissed : Prop := EachStrict fun Γ M P r => 2 ^ 51 ≤ P.ids.length * steers →
  M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart strict g)
    (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (P.ask strict) x) ≤ 2⁻¹ ^ 59 + r / 2 ^ 289
/-- **A used block is not bound again.** The network of `ReuseShows` gets no difference of two answers, for each number of pools and each `δ`. -/
def ReuseRefused : Prop := EachStrict fun _ M P _ => ∀ δ, AllTables fun E =>
  M.adv E P.C (fun l _ => pure (l ≠ [])) (P.network strict (P.askTwice strict · · · · δ)) = 0
/-- **So it misses the key.** -/
def ReuseMissed : Prop := EachStrict fun _ M P r => ∀ δ, AllTables fun E => M.adv E P.C (M.recovered fun g _ => FirstPart strict g)
  (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (P.askTwice strict · · · · δ) x) ≤ r / 2 ^ 290

/-! ## False scores -/
/-- **`lie` is the network of the control on proofs.** -/
def SameLiar : Prop := ∀ (κ : Duties) Γ (P : Probe Γ), ¬ κ.proofs → P.lie κ = P.ask κ
/-- **The check of proofs stops nearly all false scores.** The proof of `j` holds only if the true sum lies within the slack of the start of the window.
Without the check a pool answers as often as steering finds a challenge (`Probes`, `Answers`). The bound passes one from 323 pools at 5 of 5 to 20,453 pools at 17 of 25 on the wider key. -/
def LiarRare : Prop := EachStrict fun Γ M P r => AllTables fun E => M.adv E P.C (fun l _ => pure (l ≠ [])) (P.network strict (P.lie strict)) ≤
  P.ids.length * (0.0073 * Real.exp (-(Γ.ρ.level / 1000))) + 2⁻¹ ^ 290 + r / 2 ^ 700
/-- **The answers that remain give the handed vector**, rounded up or down at `T < N`, if they are varied, and from many pools. -/
def LiarIdle : Prop := EachStrict fun _ M P r => AllTables fun E =>
  M.adv E P.C (fun l g => pure (Varied l ∧ ¬ P.Idle g (leastSquares l))) (P.network strict (P.lie strict)) ≤ 2⁻¹ ^ 60 + r / 2 ^ 700
def LiarLands : Prop := EachStrict fun Γ M P r => 2 ^ 56 ≤ P.ids.length * steers →
  1 - 2⁻¹ ^ 59 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (fun l g => pure (P.Idle g (leastSquares l))) (P.network strict (P.lie strict))
/-- **The lying network misses the key**, at one place or more. -/
def LiarMisses : Prop := EachStrict fun Γ M P r => 2 ^ 56 ≤ P.ids.length * steers →
  M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart strict g)
    (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (P.lie strict) x) ≤ 2⁻¹ ^ 59 + r / 2 ^ 289

end Glaze.Game.Untested
