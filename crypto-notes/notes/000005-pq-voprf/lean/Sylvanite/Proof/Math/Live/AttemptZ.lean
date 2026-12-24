import Sylvanite.Proof.Math.Live.AttemptDefs
import Sylvanite.Proof.Math.Nizk.Client
import Sylvanite.Proof.Math.Live.SubGInt
import Sylvanite.Proof.Math.Live.SubGLaws
/-! The honest prover passes the test on `z`. -/
open ENNReal Matrix
namespace Sylvanite.Live
open Privacy Nizk Math.Projection

/-- The chance that `z` fails its test is at most `e / 10^6`: a tail for each entry and a
chi-square tail (with free parameter `u`), for variance proxy `X / 2` plus the mask's. -/
def zCheck (l : Spec.Sample.Ladder) (J X T zb : ℕ) (u : ℚ) (e : ℕ) : Bool :=
  let v : ℚ := X / 2 + ladVar l
  l.ok && decide (J % 2 = 0 ∧ 0 ≤ u ∧ u < 1 ∧
    J * (2 * expUp (-((2 ^ (zb - 1)) ^ 2 / (2 * v)))) + gammaUp (J / 2) u (u * T / (2 * v))
      ≤ e / 10 ^ 6)

theorem zBound {l J X T zb u e} (h : zCheck l J X T zb u e = true) :
    ZBound J (Sample.width l) X T zb (e / 10 ^ 6) := by
  simp only [zCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hJ, h0, h1, h⟩ := h
  intro c s hs
  have hv : (0 : ℚ) < X / 2 + ladVar l := by have := ladVar_pos hl; positivity
  have g := (subG_masked (subG_ladder (ι := Fin J) hl) Sampler.isBin1_pairDiff s (S := X)
    (by unfold sqNorm; exact_mod_cast hs)).mono (w := (X / 2 + ladVar l : ℚ)) (by push_cast; rfl)
  have a := g.tail_max_num hv (Z := 2 ^ (zb - 1)) (by positivity)
  have b := g.norm_tail_num (T := T) hv (n := J / 2) (by rw [Fintype.card_fin]; omega) h0 h1
  have eq : ((binMat Sampler.pairDiff (Fin J) (Fin c)).bind fun R =>
      (dGaussVec (fun _ => Sample.width l) 0).map fun y => R *ᵥ s + y) =
      ((dGaussVec (fun _ => Sample.width l) 0).bind fun y =>
        (binMat Sampler.pairDiff (Fin J) (Fin c)).map (y, ·)).map fun b => b.2 *ᵥ s + b.1 := by
    rw [map_bind_map, bind_map_comm]
  rw [eq, Pr_map]
  refine (Pr_or _ _ _).trans ((add_le_add ((Pr_mono' _ fun x hx => ?_).trans a)
    ((Pr_mono' _ fun x hx => ?_).trans b)).trans ?_)
  · exact hx.imp fun i hi => by exact_mod_cast hi
  · exact_mod_cast hx
  · have p1 := expUp_nonneg (-((2 ^ (zb - 1)) ^ 2 / (2 * (X / 2 + ladVar l))))
    have p2 : 0 ≤ gammaUp (J / 2) u (u * T / (2 * (X / 2 + ladVar l))) := expUp_nonneg _
    rw [← ENNReal.ofReal_add (by positivity) (by exact_mod_cast p2), Fintype.card_fin,
      ← ENNReal.ofReal_natCast e, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    have h' := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h' ⊢
    exact ENNReal.ofReal_le_ofReal h'

variable {q B m k J c : ℕ} [Fact q.Prime] {St : Type} (p : Proj q St m k J c)

theorem abs_valMinAbs_le (z : ℤ) : |(z : ZMod q).valMinAbs| ≤ |z| := by
  have := ZMod.natAbs_min_of_le_div_two q (z : ZMod q).valMinAbs z (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast this

/-- If `zok` fails on `z` reduced modulo `q`, then `z` has an entry of size at least `2^(zb-1)` or squared norm above
`T2`. -/
theorem zok_false {z : Fin J → ℤ} (h : p.zok (fun i => (z i : ZMod q)) = false) :
    (∃ i, 2 ^ (p.zb - 1) ≤ |z i|) ∨ (p.T2 : ℤ) < ∑ i, z i ^ 2 := by
  by_contra hc
  simp only [not_or, not_exists, not_le, not_lt] at hc
  refine absurd h (Bool.not_eq_false _ ▸ decide_eq_true ⟨fun i => ?_, le_trans ?_ hc.2⟩)
  · have := abs_lt.1 ((abs_valMinAbs_le (q := q) (z i)).trans_lt (hc.1 i))
    exact ⟨this.1.le, this.2⟩
  · exact Finset.sum_le_sum fun i _ => sq_le_sq.2 (abs_valMinAbs_le _)

variable {σ : ℝ} {X : ℕ} {φ ε : ℝ≥0∞} (hZ : ZBound J σ X p.T2 p.zb φ) (hJ : 4 ∣ J) (hc : 8 ∣ c)
  (hB : J / 4 * (c / 8) ≤ 17 * B) (sid : Fin 2) {M : Type} {D : PMF M} {y : M → Fin J → ℤ}
  (hD : Close ε (D.map y) (dGaussVec (fun _ => σ) 0))
include hZ hJ hc hB hD

theorem zok_int {s : Fin c → ℤ} (hs : ∑ j, s j ^ 2 ≤ X) :
    (Ex D fun a => Pr (U (Raw B)) fun x =>
      p.zok (fun r => (((x.binZ sid J c *ᵥ s + y a) r : ℤ) : ZMod q)) = false) ≤ φ + ε := by
  have h := hZ c s hs
  rw [← Raw.law_binZ sid hJ hc hB, PMF.bind_map, Function.comp_def, ← bind_map_comm
    (f := fun y (x : Raw B) => x.binZ sid J c *ᵥ s + y), pr_bind_ex] at h
  refine le_trans ?_ (((hD.ex_le _ fun _ => Pr_le_one _ _).trans (add_le_add h le_rfl)))
  rw [ex_map]
  exact ex_mono _ fun a _ => by rw [Pr_map]; exact Pr_mono' _ fun x hx => zok_false p hx

theorem zok_mod {s : Fin c → ZMod q} (hs : normSq s ≤ X) :
    (Ex D fun a => Pr (U (Raw B)) fun x =>
      p.zok (fun r => ∑ j : Fin c, x.bin q c sid r j * s j + (y a r : ZMod q)) = false)
      ≤ φ + ε := by
  refine le_trans (le_of_eq ?_) (zok_int p hZ hJ hc hB sid hD hs)
  simp only [mulVec, dotProduct, Pi.add_apply, Int.cast_add, Int.cast_sum, Int.cast_mul,
    ZMod.coe_valMinAbs]
  rfl

end Sylvanite.Live
