import Ml87.Glaze.Game.Proof.Plan
import Ml87.Glaze.Game.Proof.Near
import Ml87.Glaze.JointTest.Statement.Near
import Ml87.Glaze.JointTest.Proof.NearReach
-- A copy of `Glaze.Game.Proof.Top` at the constants of ML-DSA-87.
/-! # The parts give the claims -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical Real
open Finset hiding image

theorem toKeyOnly_of (forges : ForgesNear) (fails : FailsAtPick) (hF : Filled) (hC : Calling) (hS : Sessions) (hM : Premises)
    (hK : Keys) : ToKeyOnly := by
  intro Γ n C U j A fit sub cnt
  choose heavy cover near using fun t => Near.near_all (fit.chances t) (fit.covers t).1 (Γ.heavy t) fun C h e c a b s f =>
    ((fit.covers t).2 C h e c a b s f).imp fun _ => And.symm
  let t : (Γ.test U n.Z).Team → (Γ.test U n.Z).Entries → Chal → PMF ((Γ.test U n.Z).Toss × ℤ) :=
    (Setting.test { Γ with heavy } U n.Z).tilted
  obtain ⟨meets, rare⟩ := hM { Γ with heavy } n U ⟨fit.row, fit.sized, fit.dealer, fit.chances, fun t => ⟨(fit.covers t).1, fun C h e c a b s f =>
    ⟨0, fun x => (cover t C h e c a b s f x).trans le_self_add, by simp⟩⟩, fit.order⟩ cover
  replace meets : ((Γ.test U n.Z).retilt t).Meets (Good Γ) (n.figures Γ.ρ.m) := meets
  obtain ⟨bad, rate, card, -⟩ := hK Γ n U fit
  have f := hF Γ n C U j A fit sub cnt
  have s := hS Γ n C U j A fit sub cnt
  have c := hC Γ n C U j A fit sub cnt
  have w := forges (Γ.test U n.Z) t n.spill (Good Γ) (n.figures Γ.ρ.m) n.counts (keyed Γ.ρ) (Passed Γ) n.R _ n.calls n.moves meets
    (fit.covers 0).1 (fun _ _ _ _ => near ..) fit.order.2.2 rate (c j)
  have e (l) := (Proof.reaches_over t _ _ _).trans (fails ((Γ.test U n.Z).retilt t) (Good Γ) (n.figures Γ.ρ.m) n.counts
    (given (keyed Γ.ρ) (Passed Γ)) _ _ n.calls n.moves n.fail meets (Proof.calls_over t (c l)) (fit.chances 0).ranges.2.2.1 rare)
  have sum := (sum_le_sum fun l (_ : l ∈ U.1ᶜ) => (e l).trans (add_le_add_left (add_le_add_left bad _) _))
  rw [sum_const, card, nsmul_eq_mul] at sum
  have a0 : n.α ≠ 0 := by have := fit.order.1; positivity
  have pw : exp (n.α * n.price Γ.ρ.m) ^ ((n.Qs : ℝ) / n.α) = exp (n.Qs * n.price Γ.ρ.m) := by
    rw [← exp_mul]; congr 1; field_simp
  simp only [Numbers.figures, Numbers.counts, pw] at w sum
  simp only [Numbers.bound, Numbers.small, Numbers.figures, Numbers.counts, forger, shownDeal] at *
  generalize (2⁻¹ : ℝ) ^ 290 = b at *
  nlinarith [w, sum, s, f, bad]

/-- The bound grows with the advantage of the forger. -/
theorem Numbers.bound_mono {Γ : Setting} {n : Numbers} (fit : Γ.Fits n) (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    n.bound m x ≤ n.bound m y := by
  have es : 0 ≤ Numbers.es := by norm_num [Numbers.es, smoothFactor]
  have hZ : 0 ≤ n.Z := zero_le_one.trans (fit.chances 0).ranges.1
  have hR : 0 ≤ n.R := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (not_le.1 c).le
    linarith [fit.dealer.rate]
  have hL : 0 ≤ loopFactor (n.figures m) n.L := div_nonneg (pow_nonneg es _) (sub_nonneg.2 (exp_le_one_iff.2 (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))))
  have ha : 0 ≤ 1 - 1 / n.α := sub_nonneg.2 ((div_le_one (by linarith [fit.order.1])).2 (by linarith [fit.order.1]))
  have hs := (fit.covers 0).1
  unfold Numbers.bound
  gcongr
theorem keyOnly_nonneg {K : Type} (deal : PMF (K × Pair)) (B : K → Public → P (Bytes × Sig)) : 0 ≤ keyOnly deal B :=
  ENNReal.toReal_nonneg

theorem toLattices_of (top : ToKeyOnly) (ends : Ends) (hK : Keys) : ToLattices := by
  intro Γ n C U j A fit sub cnt e
  obtain ⟨split, shift⟩ := ends _ (forger n C U j A)
  refine (top Γ n C U j A fit sub cnt).trans (Numbers.bound_mono fit _ (keyOnly_nonneg _ _) ((split _).trans_eq ?_))
  rw [← shift _ _ Deal.secret, ← (hK Γ n U fit).2.2.2 e]

theorem forgerCounts_of (calls : ForgerCalls) (hC : Calling) : ForgerCounts := fun Γ n C U j A fit sub cnt =>
  calls (Γ.test U n.Z) n.counts _ n.calls n.moves (hC Γ n C U j A fit sub cnt j)

end Glaze.Game
