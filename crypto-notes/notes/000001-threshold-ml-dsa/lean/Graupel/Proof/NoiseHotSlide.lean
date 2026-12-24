import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.OneHot
open Finset Graupel.Proof.Rows

theorem along_zero (a : Fin 256) : rotate a 0 = a := Fin.ext (by simp only [rotate]; omega)
theorem along_along (a : Fin 256) (d d' : ℕ) : rotate (rotate a d) d' = rotate a (d + d') :=
  Fin.ext (by simp only [rotate]; omega)
def slide (d : ℕ) (v : Values) : Values := fun s => v (s.1, s.2.1, rotate s.2.2 d)
theorem slide_zero (v : Values) : slide 0 v = v := funext fun s => by simp only [slide, along_zero]
theorem slide_slide (d d' : ℕ) (v : Values) : slide d' (slide d v) = slide (d' + d) v :=
  funext fun s => by simp only [slide, along_along]
theorem slide_sum (d : ℕ) (t : Finset ℕ) (v : ℕ → Values) : slide d (∑ j ∈ t, v j) = ∑ j ∈ t, slide d (v j) :=
  funext fun s => by simp only [slide, Finset.sum_apply]
theorem whole_mul (m n : Slot → ℤ) : whole m * whole n = whole (m * n) := funext fun s => by simp [whole]
theorem whole_add (m n : Slot → ℤ) : whole m + whole n = whole (m + n) := funext fun s => by simp [whole]

variable [hF : Fact First] {r : Run} {a : Ct} {l e : ℕ} {f : U} {v : Values}
theorem gives_slide (h : Has r a l f e v) (he : e ≤ 4) {k : ℕ} (hk : k < 7) :
    Gives r (apply a (.rs k)) (Has r · l f e (slide (2 ^ k) v)) :=
  (gives_rs h he (by omega : k < 9)).mono fun _ x => x.cast rfl rfl (funext fun s => by simp [slide, partner, hk])
theorem gives_flip (h : Has r a l f e v) (he : e ≤ 4) :
    Gives r (apply a (.rs 7)) (Has r · l f e fun s => v (s.1, s.2.1, s.2.2 + 128)) := gives_rs h he (by norm_num : 7 < 9)
end Graupel.Proof.Noise.Slots.OneHot
