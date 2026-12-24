import Ml87.Glaze.Centred.Game.Proof.Heavy.Orbit
import Ml87.Glaze.Centred.Game.Proof.Heavy.Unwind
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Chain` at the constants of ML-DSA-87.
/-! # All vectors, given the image of one vector -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

namespace Unwind
theorem measurable_aimed (a : Vec 257) (t : Fin 257) : Measurable fun p : Vec 257 × Normals => aimed a p.1 t p.2 := Orbit.measurable_aimed a

theorem factor_symm (t : Fin 257) (w : Twist.Reals) (z : Vec 257) :
    (Twist.factor t w).symm z = Twist.flip t (Twist.Plus t w) (Twist.house (Twist.mirrorOf t w) z) := by
  have f (y : Vec 257) : Twist.flip t (Twist.Plus t w) (Twist.flip t (Twist.Plus t w) y) = y := by
    ext i; rw [Twist.flip_apply, Twist.flip_apply]; split_ifs <;> simp
  rw [LinearIsometryEquiv.symm_apply_eq, Twist.factor, LinearIsometryEquiv.trans_apply, f, Submodule.reflection_reflection]

theorem peeled_succ (a z : Vec 257) (g : Fin 257 → Normals) (t : Fin 257) :
    peeled a z g (t + 1) = Twist.house (Twist.mirrorOf t (reals (allAimed a z g t))) (peeled a z g t) := by
  have e : Fin.ofNat 257 t = t := Fin.ext (Nat.mod_eq_of_lt t.2)
  rw [← Twist.mirror'_eq (fun _ => reals (allAimed a z g t)), Twist.mirror', behind'.ideal, peeled]
  simp only [e]
  rfl

theorem back_allAimed (a z : Vec 257) (g : Fin 257 → Normals) :
    back 257 factorOf (fun t z => aimed a z t) z g = allAimed a z g := by
  refine back_eq _ _ _ _ _ _ (fun m w => ∀ i : Fin 257, m ≤ i → w i = peeled a z g m i) (fun _ _ => rfl) fun t w h => ⟨?_, fun i hi => ?_⟩
  · have e : tailOf t w = tailOf t (peeled a z g t) := by
      ext i; simp only [tailOf]; split_ifs with c
      exacts [h i c, rfl]
    rw [allAimed, aimed_eq, aimed_eq, e]
  · have e (v : Vec 257) (hv : ∀ i < t, v i = 0) : ⟪v, w⟫ = ⟪v, peeled a z g t⟫ := by
      simp only [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases c : j < t
      · simp [hv j c]
      · rw [h j (not_lt.1 c)]
    rw [factorOf, factor_symm, Twist.flip_apply, if_neg fun c => by have := c.1; omega, peeled_succ, Twist.house_apply, Twist.house_apply,
      e _ fun _ => Twist.mirrorOf_zero t _, PiLp.sub_apply, PiLp.sub_apply, h i (by omega)]

theorem rot_eq (g : Fin 257 → Normals) (y : Vec 257) : Twist.rot (fun t => reals (g t)) y =
    (List.finRange 257).foldr (fun s y => factorOf s (g s) y) y := by
  rw [Twist.rot_apply]; simp only [factorOf]

theorem measurable_allAimed (a : Vec 257) : Measurable fun p : Vec 257 × (Fin 257 → Normals) => allAimed a p.1 p.2 := by
  simpa only [back_allAimed] using
    measurable_back 257 factorOf (fun t z => aimed a z t) (fun t => (behind'.step t).meas) (measurable_aimed a)

theorem place_zero_add (s : Fin 257) : (⟨0 + s, by omega⟩ : Fin 257) = s := Fin.ext (Nat.zero_add _)

theorem law_allAimed (a : Vec 257) : (((Measure.pi long).map fun g => Twist.rot (fun t => reals (g t)) a).prod (Measure.pi long)).map
    (fun p => (allAimed a p.1 p.2, p.1)) = (Measure.pi long).map fun g => (g, Twist.rot (fun t => reals (g t)) a) := by
  have := behind'.prob
  simpa only [back_allAimed, ← rot_eq] using law_back a 257 0 rfl long factorOf (fun t z => aimed a z t) fun s => by
    rw [place_zero_add]; exact ⟨behind'.step s, measurable_aimed a s, oneStep s a⟩

theorem law_rot (a : Vec 257) : (sphereLaw 257).map (‖a‖ • ·) = (Measure.pi long).map fun g => Twist.rot (fun t => reals (g t)) a := by
  have := behind'.prob
  refine map_eq_scaled (Measure.pi long) (fun g => Twist.rot fun t => reals (g t)) ?_ (fun u => ?_) 0 a <;> simp only [rot_eq]
  · exact Twist.measurable_chain (fun t => (behind'.step t).meas) _
  · exact Twist.invariant_chain u 257 0 rfl long factorOf fun s => by rw [place_zero_add]; exact behind'.step s
end Unwind
open Unwind

theorem extends' : Extends := fun a => by
  have := behind'.prob
  have : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  have mb := measurable_allAimed a
  have ms : Measurable fun y : Vec 257 => ‖a‖ • y := by fun_prop
  refine ⟨mb, ?_⟩
  rw [← law_allAimed, ← law_rot, ← ((MeasurePreserving.mk ms rfl).prod (.id (Measure.pi long))).map_eq,
    Measure.map_map (mb.prodMk measurable_fst) (ms.prodMap measurable_id)]
  rfl

end Glaze.Game.Heavy
