import Ml87.Glaze.Groups.Proof.Session.Top
import Ml87.Glaze.Groups.Proof.Session.Keys
import Ml87.Glaze.Joined.Proof.Session.Carry
import Ml87.Glaze.Groups.Proof.Premises.Main
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Main` for keys on small groups.
/-! # The joined form over the ideal check: the parts give the claims -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical Real
open Finset hiding image

theorem toKeyOnly_of (forges : Forges) (fails : FailsAtPick) : ToKeyOnly := by
  intro Γ n C U j A fit sub cnt
  obtain ⟨heavy, cover, near⟩ := nearby Γ n U fit
  obtain ⟨meets, rare⟩ := premises Γ n U heavy fit cover
  obtain ⟨bad, rate, card⟩ := keyed_holds Γ n U fit
  have f := filled Γ n C U j A fit sub cnt
  have s := reduced Γ n C U j A fit sub cnt
  have c := calling Γ n C U j A fit sub cnt
  have L := fit.order.2.2.2
  have small (B : Team Γ) : B.order.K ≤ n.L := (lines_sizes _ (fit.lines.2 _)).2.2.2.2.2.2.1.trans (le_trans (by norm_num) L)
  have w := forges (Γ.test U n.Z) (Γ.tiltedBy U n.Z heavy) n.spill (Good Γ) (n.figures Γ.ρ.m) n.counts (keyed Γ.ρ) (Passed Γ) n.R _ n.calls n.moves meets
    (fit.covers 0).1 (fun _ _ _ _ => near ..) (lt_of_lt_of_le (by norm_num) L) small rate (c j)
  have e (l) := (Over.reaches_over (T := Γ.test U n.Z) (Γ.tiltedBy U n.Z heavy) _ _ _).trans_le (fails _ (Good Γ) (n.figures Γ.ρ.m) n.counts
    (given (keyed Γ.ρ) (Passed Γ)) _ _ n.calls n.moves n.fail meets small (Over.calls_over _ (c l)) (fit.chances 0).1.ranges.2.2 rare)
  have sum := (sum_le_sum fun l (_ : l ∈ U.1ᶜ) => (e l).trans (add_le_add_left (add_le_add_left bad _) _))
  rw [sum_const, card, nsmul_eq_mul] at sum
  have a0 : n.α ≠ 0 := by have := fit.order.1; positivity
  have pw : exp (n.α * price n.α Γ.ρ.m) ^ ((n.Qs : ℝ) / n.α) = exp (n.Qs * price n.α Γ.ρ.m) := by
    rw [← exp_mul]; congr 1; field_simp
  simp only [Numbers.figures, Numbers.counts, pw] at w sum
  simp only [Numbers.bound, Numbers.small, Numbers.figures, Numbers.counts, forger, shownDeal] at *
  generalize (2⁻¹ : ℝ) ^ 290 = b at *
  linear_combination w + sum + s + f + bad
theorem forgerCounts_of (calls : ForgerCalls) : ForgerCounts := fun Γ n C U j A fit sub cnt =>
  calls (Γ.test U n.Z) n.counts _ n.calls n.moves (calling Γ n C U j A fit sub cnt j)

end Glaze.Game.Joined
