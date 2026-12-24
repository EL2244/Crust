import Glaze.Game.Quantum.Proof.Sessions.Ends
import Glaze.Game.Proof.Whole
import Glaze.Game.Proof.Generated.ShiftEndsFilled
/-! # Sessions against quantum calls: the parts give the claims -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
open Sess
variable {Γ : Setting} {n : Numbers}

/-- The parties of `U` outside `C` may be run by the adversary, whatever its counts. -/
theorem filled_any {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} (sub : C ⊆ U.1) (A) :
    advantage n C A ≤ (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin (fill (model Γ n.Qa n.Qs) C A) :=
  Prog.Below.pr (fill_below (fillable ..) sub (fun f _ _ _ F => Generated.Ending.won f F) A) _
theorem near_between {l l' r r' x e : ℝ} (h : Near l r x e) (a : l' ≤ l) (b : r ≤ r') : Near l' r' x e :=
  (sqrt_le_sqrt a).trans (h.trans (add_le_add_left (sqrt_le_sqrt (add_le_add_left b e)) x))

theorem toKeyOnly_of (hA : Hops) (hB : Cut) (hC : Tied) (hD : Ends) : ToKeyOnly := by
  intro Γ n C U j A v fit sub g
  obtain ⟨cut, orderly⟩ := hB.1 Γ n U (fill (model Γ n.Qa n.Qs) C A) fit.row
  obtain ⟨gains, costs⟩ := hB.2 Γ n C U j A v fit sub g
  have hop := hA Γ U.1 _ v _ g.1 gains costs orderly
  rw [(keys Γ n U fit).2.2.1, show 2 * (2 ^ 17 * (n.qM + 1)) = own n by unfold own; omega] at hop
  have e : (2 : ℝ) * (2 ^ 17 * (n.qM + 1) : ℕ) = own n := by unfold own; push_cast; ring
  rw [e] at hop
  exact near_between hop ((filled_any sub A).trans cut) ((hC Γ n U _ fit.row).trans (hD Γ n C U j A v fit sub g))
/-- The bound grows with the advantage of the forger. -/
theorem bound_mono (fit : Γ.Fits n) (v : Gains) (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : bound n v m x ≤ bound n v m y := by
  have es : 0 ≤ Numbers.es := by norm_num [Numbers.es, smoothFactor]
  have hZ : 0 ≤ n.Z := zero_le_one.trans fit.chances.ranges.1
  have hR : 0 ≤ n.R := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (not_le.1 c).le
    linarith [fit.dealer.rate]
  have hL : 0 ≤ loopFactor (n.figures m) n.L := div_nonneg (pow_nonneg es _) (sub_nonneg.2 (exp_le_one_iff.2 (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))))
  have ha : 0 ≤ 1 - 1 / n.α := sub_nonneg.2 ((div_le_one (by linarith [fit.order.1])).2 (by linarith [fit.order.1]))
  have hs := fit.covers.1
  have hc : 0 ≤ JointTest.Quantum.clash (atCore n v) n.counts n.moves := add_nonneg (le_max_right ..) (by positivity)
  simp only [bound]
  gcongr
theorem toLattices_of (top : ToKeyOnly) : ToLattices := fun Γ n C U j A v fit sub g =>
  near_between (top Γ n C U j A v fit sub g) le_rfl (bound_mono fit v _ (keyOnly_nonneg ..) (keyOnly_le_hardness fit U _))

end Glaze.Game.Quantum.Sessions
