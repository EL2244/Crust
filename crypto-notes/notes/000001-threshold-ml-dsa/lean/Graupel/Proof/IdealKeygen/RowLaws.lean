import Graupel.Proof.Top.RowHop
import Graupel.Statement.IdealKeygen.Layers
open Graupel.Proof
/-! # Graupel after the ideal key generation: the rows at width 3.2 from the samples of the two problems -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Graupel.Seed
open Graupel.Proof.Rows (elt_add)
open Graupel.Proof.Two.Rows (switch_kind)
open Graupel.Proof.Weights (each_push)
open Graupel.Lock (each_bind each_pmf_map)
attribute [local irreducible] rowsUnderSk rowsUnderOk

/-- The halves c0 for the halves a, real or uniform. -/
def half (T : Rows) (real : Bool) (a : T.R) (x : T.Sec) (m : T.R) : PMF T.R := if real then T.body a x m else unif _
theorem samples_eq (T : Rows) (b : Bool) (x m) : T.samples b x m = (unif T.R).bind fun a => (half T b a x m).map (a, ·) := by
  cases b
  · exact ext_mean fun g => by simp only [Rows.samples, half, Bool.false_eq_true, if_false, mean_unif_prod, mean_bind, mean_map]
  · rfl
theorem half_add (T : Rows) (b : Bool) (a x m m') : (half T b a x m).map (· + m') = half T b a x (m + m') := by
  cases b
  · exact Hops.unif_map_equiv (Equiv.addRight m')
  · exact (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun e => add_assoc ..))
theorem arrange_noise : openingRows.noise.map arrangeOk = narrowOk.noise := by
  have kind (i : Fin rowsUnderOk.length) : narrowError rowsUnderOk[i] = partsOf (gauss 3.2) := by rw [narrowError, switch_kind]
  show (Seal.wrap (each 48 fun _ => (coefficientsOf (gauss 3.2)).map LockRing.element)).map arrangeOk = _
  rw [Seal.wrap_eq, each_push, PMF.map_comp, show arrangeOk ∘ _ = ofBlocks ∘ blocksOf _ from funext arrange_cut8, ← PMF.map_comp,
    each_blocks six_rows]
  refine ext_mean fun g => ?_
  simp only [both, mean_map, mean_bind, mean_bind', mean_pure', narrowErrors, Seal.wrap_eq, kind, each_push]
  rfl
/-- The samples, rearranged and with h added to the halves c1, are rows under ok with the payload h ok. -/
theorem arrange_samples (b : Bool) (ok : Coefficients) (h : rowsOk.R) : (openingRows.samples b ok 0).map
    (fun y => (arrangeOk y.1 + h, arrangeOk y.2)) = narrowOk.samples b ok (h * rowsOk.into ok) := by
  have one := samples_map (T := openingRows) (T' := narrowOk) arrangeHom arrange_onto (arrange_mul · ok) arrange_noise b 0
  have two : (narrowOk.samples b ok 0).map (fun y => (y.1 + h, y.2)) = narrowOk.samples b ok (0 + h * rowsOk.into ok) := by
    cases b
    exacts [Two.Sign.drawn_uniform narrowOk .., Two.Sign.drawn_moved narrowOk ..]
  rw [← one, PMF.map_comp, zero_add] at two
  simp only [add_zero, comp_def] at two
  exact two
theorem width_eq (r : Row) : partsOf (gauss 3.2) = (extra r).bind fun a => (narrowError r).map (· + a) := by
  have none (p : PMF Parts) : p = (PMF.pure 0).bind fun a => p.map (· + a) := by
    simp only [PMF.pure_bind, add_zero]; exact (PMF.map_id p).symm
  have only (p : PMF Parts) : p = p.bind fun a => (PMF.pure 0).map (· + a) := by
    simp only [PMF.pure_map, zero_add, PMF.bind_pure]
  unfold narrowError Seed.extra
  cases r.kind <;> first | exact none _ | exact only _
theorem noise_split : circularRows.noise =
    narrow.bind fun e => narrowSk.noise.map (· + fun i => RingSk.reduce _ (RingSk.element (placed e i))) := by
  have all : (each _ fun i : Fin rowsUnderSk.length => extra rowsUnderSk[i]) = narrow.map placed :=
    each_extend seedAt_injective _ 0 (fun b => extra_on ((seed_iff b _).2 rfl)) fun i h =>
      extra_off (by simpa only [seed_iff] using h)
  dsimp only [circularRows]
  rw [Seal.wrap_eq, show (fun _ : Fin rowsUnderSk.length => partsOf (gauss 3.2)) = _ from funext fun i => width_eq rowsUnderSk[i],
    each_bind, all, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  rw [comp_apply, each_pmf_map, PMF.map_comp]
  refine Eq.trans ?_ ((congrArg (PMF.map _) (Seal.wrap_eq _)).trans (PMF.map_comp ..)).symm
  exact congrArg (PMF.map · _) (funext fun n => funext fun i => (congrArg _ (elt_add ..)).trans (map_add ..))
/-- The rows under sk for the seed values v + tp e are the rows of the problem plus the payloads that read no sk. -/
theorem body_split (a S v s γ) : (narrow.bind fun e => narrowSk.body a (S, joined v e) (payloadSk (S, joined v e) s γ)) =
    (circularRows.body a S (payloadSk (S, 0) 0 0)).map (· + payloadSk (0, v) s γ) := by
  unfold Rows.body
  rw [noise_split]
  simp only [PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun e => congrArg (PMF.map · _) (funext fun n => ?_))
  show -(a * rowsSk.into (S, 0)) + n + payloadSk (S, joined v e) s γ =
    -(a * rowsSk.into (S, 0)) + (n + fun i => RingSk.reduce _ (RingSk.element (placed e i))) + payloadSk (S, 0) 0 0 + payloadSk (0, v) s γ
  rw [pay_joined, pay_split]; abel
end Graupel.IdealKeygen
