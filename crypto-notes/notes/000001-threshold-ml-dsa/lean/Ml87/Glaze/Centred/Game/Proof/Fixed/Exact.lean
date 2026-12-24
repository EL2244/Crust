import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Ml87.Glaze.Centred.Game.Proof.Premises.Masses
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.JointTest.Proof.LooksSwap
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Exact` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: the exact attempt as one draw of direction and radius -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof Prem
open scoped ENNReal
variable {ρ : Row} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ}

instance : Countable Entry :=
  Function.Injective.countable (f := fun e : Entry => (e.κ, e.a, e.j, e.j')) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa using h

theorem reads_map {X β γ : Type} [MeasurableSpace X] [Countable β] {k : X → PMF β} (hk : Reads k) (f : β → γ) :
    Reads fun x => (k x).map f := measurable_bind (l := fun _ b => .pure (f b)) hk fun _ _ => measurable_const

theorem reads_nonce (row : ρ ∈ rows) (even : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) (pass : ρ.Passes x κ) :
    Reads (nonceLaw (images A) ((ρ.checked x κ).party 0)) := by
  obtain ⟨c, fit⟩ := exists_fit
  have h := (signer row (by rwa [inv_pow, ← one_div]) pass.2 fit).honest
  exact measurable_nonceLaw (P := partyAt ρ x κ c) h.2.1 h.2.2 (by norm_num)

theorem reads_score (o : Option Chal) :
    Reads fun g => (o.elim (pure 0) fun c => dithered ((partyAt ρ x κ c).padded g) : PMF ℤ) := fun n => by
  cases o with
  | none => exact measurable_const
  | some c => exact measurable_dithered_padded _ n

/-- The values of an exact attempt, for the entry `e`, the direction `u` and the radius `r`. -/
def shownAt (ρ : Row) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal) (e : Entry)
    (u : Vec 257) (r : ℝ) : PMF (Entry × (ℤ × Pair) × ℤ) :=
  (exactAt ρ A x κ (fun y => c e (round (2 ^ 10 * r), y)) (r • R.exact (w e).word u)).map fun y => (e, (round (2 ^ 10 * r), y.1), y.2)

variable (hN : Reads (nonceLaw (images A) ((ρ.checked x κ).party 0))) (w : Entry → Twist R) (c : Entry → ℤ × Pair → Option Chal)
include hN

theorem reads_exactAt (c : Pair → Option Chal) : Reads (exactAt ρ A x κ c) :=
  measurable_bind hN fun _ => measurable_bind (reads_score _) fun _ _ => measurable_const

theorem reads_shownAt (e : Entry) : Reads fun z : Vec 257 × ℝ => shownAt ρ A x κ w c e z.1 z.2 := fun b =>
  measurable_at (φ := fun k z => (exactAt ρ A x κ (fun y => c e (k, y)) (latentOf (w e) z)).map (fun y => (e, (k, y.1), y.2)) b)
    measurable_radiusOf fun _ => reads_map ((reads_exactAt hN _).comp (measurable_latentOf _)) _ b

theorem reads_radius (e : Entry) (u : Vec 257) : Reads (shownAt ρ A x κ w c e u) := fun b =>
  Measurable.comp (g := fun z : Vec 257 × ℝ => shownAt ρ A x κ w c e z.1 z.2 b) (f := Prod.mk u) (reads_shownAt hN w c e b)
    measurable_prodMk_left

theorem reads_direction (j : ZMod 32 × ZMod 32) : Reads fun u : Vec 257 =>
    let e : Entry := ⟨κ, fun t => round (2 ^ 12 * u t), j.1, j.2⟩; mix (within (e.shell (w e))) (shownAt ρ A x κ w c e u) := fun b =>
  measurable_at (φ := fun a u => let e : Entry := ⟨κ, a, j.1, j.2⟩; mix (within (e.shell (w e))) (shownAt ρ A x κ w c e u) b)
    measurable_direction fun a => by
      have : IsProbabilityMeasure (within (Entry.shell ⟨κ, a, j.1, j.2⟩ (w ⟨κ, a, j.1, j.2⟩))) := within_prob (shell_lt ..)
      simp only [mix_apply _ (reads_radius hN w c _ _)]
      exact (reads_shownAt hN w c _ b).lintegral_prod_right'

omit hN in
theorem exactForm : ExactForm := by
  intro ρ row R A x κ w c even pass
  have hN := reads_nonce row even pass
  refine ext_mean fun φ => ?_
  let G (e : Entry) (r : ℤ) (g : Vec 257) := mean (exactAt ρ A x κ (fun y => c e (r, y)) g) fun y => φ (e, (r, y.1), y.2)
  have hG (e r) : Measurable (G e r) := measurable_mean (reads_exactAt hN _) fun _ => measurable_const
  let K (e : Entry) (r : ℤ) (ν : Measure (Vec 257)) := mean (look ν (nonceLaw (images A) ((ρ.checked x κ).party 0))) fun y =>
    mean ((c e (r, parts y.1)).elim (pure 0) (scored ρ x κ y.2)) fun n => φ (e, (r, parts y.1), n)
  have hK (e r ν) (_ : IsProbabilityMeasure ν) : K e r ν = ∫⁻ g, G e r g ∂ν := by
    simp only [G, exactAt, mean_bind', mean_pure']
    rw [← mean_look_lintegral ν hN (φ := fun y g => mean ((c e (r, parts y)).elim (pure 0)
      fun c => dithered ((partyAt ρ x κ c).padded g)) fun n => φ (e, (r, parts y), n))
      fun y => measurable_mean (reads_score _) fun _ => measurable_const]
    refine mean_congr _ fun y hy => ?_
    have := look_prob ν hN y hy
    cases c e (r, parts y.1) with
    | none => simp only [Option.elim, mean_pure', lintegral_const, measure_univ, mul_one]
    | some c' => exact mean_scored ..
  rw [mean_bind, mean_unif_prod]
  simp only [RowDraws.shows, RowDraws.exact, listed, committed, mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun j' => ?_)
  have P (e : Entry) : IsProbabilityMeasure (within (e.shell (w e))) := within_prob (shell_lt ..)
  have m (e : Entry) : Measurable fun z : Vec 257 × ℝ => G e (radiusOf z) (latentOf (w e) z) :=
    measurable_at (φ := fun r z => G e r (latentOf (w e) z)) measurable_radiusOf fun r => (hG _ r).comp (measurable_latentOf _)
  refine (mean_look_pure (φ := fun a u => ∫⁻ r, G ⟨κ, a, j, j'⟩ (radiusOf (u, r)) (latentOf (w ⟨κ, a, j, j'⟩) (u, r))
    ∂within (Entry.shell ⟨κ, a, j, j'⟩ (w ⟨κ, a, j, j'⟩))) _ measurable_direction (fun a => (m _).lintegral_prod_right')
    fun a ν _ => (mean_radius _ (ν.prod (within (Entry.shell ⟨κ, a, j, j'⟩ (w ⟨κ, a, j, j'⟩)))) (hG _) (hK _)).trans
      (lintegral_prod _ (m _).aemeasurable)).trans ?_
  refine Eq.trans (lintegral_congr fun u => ?_) (mean_mix _ (reads_direction hN w c (j, j')) φ).symm
  refine Eq.trans (lintegral_congr fun r => ?_) (mean_mix _ (reads_radius hN w c _ u) φ).symm
  exact (mean_map ..).symm

end Glaze.Game.Fixed
