import Ml87.Glaze.Centred.Game.Proof.Fixed.Exact
import Ml87.Glaze.Joined.Statement.Fixed
import Ml87.Glaze.Joined.Proof.Ripple.Masses
-- A copy of `Glaze.Joined.Proof.Fixed.Exact` at the constants of ML-DSA-87.
/-! # The exact attempt as one draw of direction and radius -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof
open Prem (measurable_at measurable_radiusOf measurable_latentOf measurable_direction mean_look_pure mean_radius exists_fit latentOf radiusOf within_prob shell_lt)
open Fixed (reads_map)
open scoped ENNReal
variable {L : Line} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ}

instance : Countable Entry :=
  Function.Injective.countable (f := fun e : Entry => (e.κ, e.a, e.d, e.j, e.j')) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simpa using h

instance : Inhabited Entry := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- The exact nonce and score at the latent `g`. -/
def exactAt (L : Line) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (c : Pair → Option Chal) (g : Vec 257) : PMF (Pair × ℤ) := do
  let y := parts (← nonceLaw (images A) ((L.checked x κ).party 0) (√(1 + L.t) • g))
  pure (y, ← (c y).elim (pure 0) fun c => dithered (L.widened x κ c g))
theorem reads_nonce (row : L ∈ lines) (even : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) (pass : L.Passes x κ) : Reads fun g : Vec 257 => nonceLaw (images A) ((L.checked x κ).party 0) (√(1 + L.t) • g) := by
  obtain ⟨c, fit⟩ := exists_fit
  exact Rip.measurable_nonce (P := Rip.partyAt L x κ c) (Rip.signer row (by rwa [inv_pow, ← one_div]) pass fit)
theorem reads_score (o : Option Chal) : Reads fun g => (o.elim (pure 0) fun c => dithered (L.widened x κ c g) : PMF ℤ) := fun n => by
  cases o with
  | none => exact measurable_const
  | some c => exact Rip.measurable_dithered_wscore L.t (Rip.partyAt L x κ c) n
/-- The values of an exact attempt, for the entry `e`, the direction `u` and the radius `r`. -/
def shownAt (L : Line) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal) (e : Entry)
    (u : Vec 257) (r : ℝ) : PMF (Entry × (ℤ × Pair) × ℤ) :=
  (exactAt L A x κ (fun y => c e (round (2 ^ 10 * r), y)) (r • R.exact (w e).1.word u)).map fun y => (e, (round (2 ^ 10 * r), y.1), y.2)

variable (hN : Reads fun g : Vec 257 => nonceLaw (images A) ((L.checked x κ).party 0) (√(1 + L.t) • g)) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal)
include hN

theorem reads_exactAt (c : Pair → Option Chal) : Reads (exactAt L A x κ c) :=
  measurable_bind hN fun _ => measurable_bind (reads_score _) fun _ _ => measurable_const

theorem reads_shownAt (e : Entry) : Reads fun z : Vec 257 × ℝ => shownAt L A x κ w c e z.1 z.2 := fun b =>
  measurable_at (φ := fun k z => (exactAt L A x κ (fun y => c e (k, y)) (latentOf (Rip.plain (w e)) z)).map (fun y => (e, (k, y.1), y.2)) b)
    measurable_radiusOf fun _ => reads_map ((reads_exactAt hN _).comp (measurable_latentOf _)) _ b

theorem reads_radius (e : Entry) (u : Vec 257) : Reads (shownAt L A x κ w c e u) := fun b =>
  Measurable.comp (g := fun z : Vec 257 × ℝ => shownAt L A x κ w c e z.1 z.2 b) (f := Prod.mk u) (reads_shownAt hN w c e b)
    measurable_prodMk_left

theorem reads_direction (j : ZMod 32 × ZMod 32) : Reads fun u : Vec 257 =>
    let e : Entry := ⟨κ, fun t => round (2 ^ 12 * u t), 1, j.1, j.2⟩; mix (within (e.shell (w e))) (shownAt L A x κ w c e u) := fun b =>
  measurable_at (φ := fun a u => let e : Entry := ⟨κ, a, 1, j.1, j.2⟩; mix (within (e.shell (w e))) (shownAt L A x κ w c e u) b)
    measurable_direction fun a => by
      have : IsProbabilityMeasure (within (Entry.shell ⟨κ, a, 1, j.1, j.2⟩ (w ⟨κ, a, 1, j.1, j.2⟩))) := within_prob (shell_lt ..)
      simp only [mix_apply _ (reads_radius hN w c _ _)]
      exact (reads_shownAt hN w c _ b).lintegral_prod_right'

omit hN in
theorem exactForm (row : L ∈ lines) (even : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) (pass : L.Passes x κ) :
    (LineDraws.exact L R).shows A x κ w c = (Common.unif (ZMod 32 × ZMod 32)).bind fun j => mix (sphereLaw 257) fun u =>
      let e : Entry := ⟨κ, fun t => round (2 ^ 12 * u t), 1, j.1, j.2⟩; mix (within (e.shell (w e))) (shownAt L A x κ w c e u) := by
  have hN := reads_nonce row even pass
  refine ext_mean fun φ => ?_
  let G (e : Entry) (r : ℤ) (g : Vec 257) := mean (exactAt L A x κ (fun y => c e (r, y)) g) fun y => φ (e, (r, y.1), y.2)
  have hG (e r) : Measurable (G e r) := measurable_mean (reads_exactAt hN _) fun _ => measurable_const
  let K (e : Entry) (r : ℤ) (ν : Measure (Vec 257)) := mean (look ν fun g : Vec 257 => nonceLaw (images A) ((L.checked x κ).party 0) (√(1 + L.t) • g)) fun y =>
    mean ((c e (r, parts y.1)).elim (pure 0) (scored L x κ y.2)) fun n => φ (e, (r, parts y.1), n)
  have hK (e r ν) (_ : IsProbabilityMeasure ν) : K e r ν = ∫⁻ g, G e r g ∂ν := by
    simp only [G, exactAt, mean_bind', mean_pure']
    rw [← mean_look_lintegral ν hN (φ := fun y g => mean ((c e (r, parts y)).elim (pure 0)
      fun c => dithered (L.widened x κ c g)) fun n => φ (e, (r, parts y), n))
      fun y => measurable_mean (reads_score _) fun _ => measurable_const]
    refine mean_congr _ fun y hy => ?_
    have := look_prob ν hN y hy
    cases c e (r, parts y.1) with
    | none => simp only [Option.elim, mean_pure', lintegral_const, measure_univ, mul_one]
    | some c' => exact Rip.mean_scored ..
  rw [mean_bind, mean_unif_prod]
  simp only [LineDraws.shows, LineDraws.exact, listed, committed, radius, mean_bind', mean_pure', mean_map]
  rw [mean_comm]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun j' => ?_)
  have P (e : Entry) : IsProbabilityMeasure (within (e.shell (w e))) := within_prob (shell_lt ..)
  have m (e : Entry) : Measurable fun z : Vec 257 × ℝ => G e (radiusOf z) (latentOf (Rip.plain (w e)) z) :=
    measurable_at (φ := fun r z => G e r (latentOf (Rip.plain (w e)) z)) measurable_radiusOf fun r => (hG _ r).comp (measurable_latentOf _)
  refine (mean_look_pure (φ := fun a u => ∫⁻ r, G ⟨κ, a, 1, j, j'⟩ (radiusOf (u, r)) (latentOf (Rip.plain (w ⟨κ, a, 1, j, j'⟩)) (u, r))
    ∂within (Entry.shell ⟨κ, a, 1, j, j'⟩ (w ⟨κ, a, 1, j, j'⟩))) _ measurable_direction (fun a => (m _).lintegral_prod_right')
    fun a ν _ => (mean_radius (Rip.plain (w ⟨κ, a, 1, j, j'⟩)) (ν.prod (within (Entry.shell ⟨κ, a, 1, j, j'⟩ (w ⟨κ, a, 1, j, j'⟩)))) (hG _) (hK _)).trans
      (lintegral_prod _ (m _).aemeasurable)).trans ?_
  refine Eq.trans (lintegral_congr fun u => ?_) (mean_mix _ (reads_direction hN w c (j, j')) φ).symm
  refine Eq.trans (lintegral_congr fun r => ?_) (mean_mix _ (reads_radius hN w c _ u) φ).symm
  exact (mean_map ..).symm

end Glaze.Game.Joined.Fix
