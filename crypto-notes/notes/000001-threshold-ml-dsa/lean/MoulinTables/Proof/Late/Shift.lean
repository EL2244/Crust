import MoulinTables.Proof.Plan
import MoulinCores.Proof.Late.BlindFacts

/-! # The noise on a coset, shifted -/
noncomputable section
namespace MoulinTables.Late
open Common Common.KeyOnly Common.Gauss Function Classical
open MoulinCores.Late (given_map_equiv)
variable {r : Row} {v : Moves}

theorem rest_shift (w : v.Wide r) (z t : Pair) : v.rest r (z + t) = (v.rest r z).map (· + t) := ext_mean fun g => by
  have h1 (i) : √(v.dev.1 i ^ 2 - r.smooth₁) ≠ 0 := (Real.sqrt_pos.2 (by have := (w.1 i).2; linarith)).ne'
  have h2 (i) : √(v.dev.2 i ^ 2 - r.smooth₂) ≠ 0 := (Real.sqrt_pos.2 (by have := (w.2 i).2; linarith)).ne'
  simp only [Moves.rest]
  rw [mean_map, mean_indep₂, mean_indep₂]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
  rw [← each_gauss_map_add h1, ← each_gauss_map_add h2, mean_map]
  simp only [mean_map]
  rfl
/-- The noise on a coset, shifted by `(c s₁, c s₂)`, is the shifted noise on the coset moved by `c t`. -/
theorem coset_shift (w : v.Wide r) (A : Mat) (s z : Pair) (c : MoulinCores.Chal) (Ω : Vec 6 Fq) :
    given (v.rest r (z + shift c s)) (image A · = Ω + scale c (image A s)) = (given (v.rest r z) (image A · = Ω)).map (· + shift c s) := by
  rw [rest_shift w]
  refine (given_map_equiv (v.rest r z) (Equiv.addRight (shift c s)) _).trans (congrArg (fun P => (given _ P).map _) (funext fun y => ?_))
  have : image A (shift c s) = scale c (image A s) := by simp only [Common.image, shift, modq_scale, app_scale, scale_add]
  simp only [Equiv.coe_addRight, Common.image_add, this, add_left_inj]

end MoulinTables.Late
