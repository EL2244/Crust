import Rime.Mldsa87.Model.StampedRows
import Rime.Mldsa87.Proof.Figures.Bridge
open Common.Negacyclic Rime.Mldsa87 Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Finset Rime.Mldsa87
open Common (Vec Fq modq scale ringMul)
open Common.Negacyclic (elt ev ext_ev ev_sum ev_scale ev_ringMul)
open Common (scale_add modq_scale)
variable {ρ : Mldsa87.Row}

theorem elt_app (A : Mat) (v : Vec 7 Fq) (r : Fin 8) : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
  funext k; simp only [elt, Mat.app, divNat_pair, modNat_pair]
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 7 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine ext_ev fun r => ?_
  rw [elt_app, ev_sum, ev_scale, elt_app, ev_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ev_ringMul, ev_ringMul, ev_scale]; ring
theorem image_scale (A : Mat) (c : Fin 256 → ℤ) (s : Pair) : Mldsa87.image A (scale c s.1, scale c s.2) = scale c (Mldsa87.image A s) := by
  unfold Mldsa87.image
  simp only [modq_scale, app_scale, scale_add]
theorem image_zero (A : Mat) : Mldsa87.image A 0 = 0 := by
  have h := Mldsa87.Constants.image_add A 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h
theorem image_sum {κ : Type} (A : Mat) (s : Finset κ) (f : κ → Pair) : Mldsa87.image A (∑ a ∈ s, f a) = ∑ a ∈ s, Mldsa87.image A (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using image_zero A
  | insert a s h ih => rw [sum_insert h, sum_insert h, Mldsa87.Constants.image_add, ih]
theorem image_mix (A : Mat) (u : Digits ρ) (R : Fin ρ.m → Pair) :
    Mldsa87.image A (mix u fun a => (R a).1, mix u fun a => (R a).2) = mix u fun a => Mldsa87.image A (R a) := by
  have h : ((mix u fun a => (R a).1, mix u fun a => (R a).2) : Pair) =
      ∑ a, (scale (u.poly a) (R a).1, scale (u.poly a) (R a).2) := by
    simp only [mix, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_self]
  rw [h, image_sum]
  simp only [image_scale, mix]
theorem mix_add {n : ℕ} {S : Type} [CommRing S] (u : Digits ρ) (v w : Fin ρ.m → Vec n S) :
    mix u (fun a => v a + w a) = mix u v + mix u w := by
  simp only [mix, scale_add, sum_add_distrib]
theorem cell_real (A : Mat) (u : Digits ρ) (R : Fin ρ.m → Pair) (x g : Pair) :
    Mldsa87.image A (x + ((mix u fun a => (R a).1, mix u fun a => (R a).2) + g)) - mix u (fun a => Mldsa87.image A (R a) + 0) =
      Mldsa87.image A (x + g) := by
  simp only [Mldsa87.Constants.image_add, image_mix, add_zero]; abel
theorem cell_gadget (A : Mat) (u : Digits ρ) (R : Fin ρ.m → Pair) (gad : Fin ρ.m → Vec 8 Fq) (x g : Pair) :
    Mldsa87.image A (x + ((mix u fun a => (R a).1, mix u fun a => (R a).2) + g)) - mix u (fun a => Mldsa87.image A (R a) + gad a) =
      Mldsa87.image A (x + g) - mix u gad := by
  simp only [Mldsa87.Constants.image_add, image_mix, mix_add]; abel
end Rime.Lemmas.OneRound.Lat
