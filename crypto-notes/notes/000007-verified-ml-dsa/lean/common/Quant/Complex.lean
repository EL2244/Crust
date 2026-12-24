import Quant.Real.Link
import Basic.Bytes
import Fips.Use
/-! Adversaries with complex amplitudes in the games. -/
namespace MlDsa.Amplitudes
open Skel Skel.Q Skel.QL
open Problems (Y)
open Sig.Real (ofRat)
open MlDsa.Quant

section
variable {Q C A O W : Type} (st : W → C → Prog Q Y (A × W)) (w₀ : W) (J : O → W → Prog Q Y Bool)
open Classical in
/-- The chance that the judge says true, for a game with the steps st. -/
noncomputable def odds (P : Prog C A O) : Rat := (((P.via st w₀).bind fun r => J r.1 r.2).run (lazy (FinSum.univ Y)) []).Pr (·.1)
open Classical in
noncomputable def world : Step (W × Table Q Y) C A := Prog.wrap st (lazy (FinSum.univ Y))
open Classical in
noncomputable def pay (r : O × (W × Table Q Y)) : Rat := ((J r.1 r.2.1).run (lazy (FinSum.univ Y)) r.2.2).Pr (·.1)
/-- The same chance for an algorithm with complex amplitudes. -/
noncomputable def oddsC [DecidableEq Q] (l : Prog Q Y (Q → Y) → Prog C A (Q → Y)) {R : Reg Q Y} (T : CP R C A O) : Sig.Real :=
  ER ((l (readAll R.y0 (R.pts ++ R.pts))).run (world st) (w₀, [])) fun r => T.run r.1 (world st) (pay J) (up R R.v0, fun _ => 0) r.2
noncomputable def ctx : Ctx Unit C A O :=
  ⟨Unit, .pure (), id, fun _ => _, fun _ => world st, fun _ => (w₀, []), fun _ => pay J,
    fun _ _ => ⟨Dist.E_test_nonneg _ (test_ind _), Dist.E_test_le_one _ (test_ind _)⟩⟩
theorem rep : Rep (fun P : Unit → Prog C A O => odds st w₀ J (P ())) (ctx st w₀ J) := fun P => by
  show odds st w₀ J (P ()) = (Dist.pure ()).E fun _ => ((P ()).run (world st) (w₀, [])).E (pay J)
  rw [Dist.E_pure]
  unfold odds world
  rw [Dist.Pr, Prog.E_run_bind, ← Prog.E_run_via]
  rfl
theorem complex [DecidableEq Q] (l : Prog Q Y (Q → Y) → Prog C A (Q → Y)) {R : Reg Q Y} (T : CP R C A O) (hT : PlainC T)
    {t : Rat} (ht : 0 < t) : let B := approx T.real t
      Plain B ∧ (∀ c cq n, T.Budget c cq n → B.Budget c cq n) ∧
      oddsC st w₀ J l T ≤ ofRat (odds st w₀ J (B.den l)) + ofRat t ∧ ofRat (odds st w₀ J (B.den l)) ≤ oddsC st w₀ J l T + ofRat t := by
  have e : oddsC st w₀ J l T = (ctx st w₀ J).valC l fun _ => T := by
    have one : ∀ f : Unit → Sig.Real, ER (Dist.pure ()) f = f () := fun f => by
      show ofRat 1 * f () + 0 = f ()
      rw [Sig.Real.ofRat_one]; grind
    exact (one fun _ => oddsC st w₀ J l T).symm
  rw [e, valC_real (rep st w₀ J)]
  exact ⟨plain_approx hT t, fun _ _ _ h => approx_budget (CP.budget_real h) t,
    realVal_close l ⟨_, rep st w₀ J⟩ (fun _ => T.real) ht⟩
end
end MlDsa.Amplitudes
