import Gyre.Unfiltered.Statement
open Common

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset

variable {S : Type} [AddCommGroup S] [Module Fq S] {n : ℕ}

namespace Ring

def ringMulL (a : Fin 256 → Fq) (j : Fin n) (k : Fin 256) : Vec n S →ₗ[Fq] S where
  toFun v := ringMul a v j k
  map_add' v w := by simp only [ringMul, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' r v := by
    simp only [ringMul, Pi.smul_apply, smul_sum, RingHom.id_apply, smul_smul, mul_comm]

def appL (A : Mat) : Vec 5 S →ₗ[Fq] Vec 6 S where
  toFun v := A.app v
  map_add' v w := by
    funext c; simp only [Mat.app, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (ringMulL (A c.divNat j) j c.modNat).map_add v w
  map_smul' r v := by
    funext c; simp only [Mat.app, Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun j _ => (ringMulL (A c.divNat j) j c.modNat).map_smul r v

def scaleL (c : Fin 256 → Fq) : Vec n S →ₗ[Fq] Vec n S where
  toFun v := scale c v
  map_add' v w := by funext i; exact (ringMulL c i.divNat i.modNat).map_add v w
  map_smul' r v := by funext i; exact (ringMulL c i.divNat i.modNat).map_smul r v

end Ring

open Gyre.Unfiltered.Ring

@[simp] theorem app_add (A : Mat) (v w : Vec 5 S) : A.app (v + w) = A.app v + A.app w := (appL A).map_add v w
@[simp] theorem app_sub (A : Mat) (v w : Vec 5 S) : A.app (v - w) = A.app v - A.app w := (appL A).map_sub v w
@[simp] theorem app_zero (A : Mat) : A.app (0 : Vec 5 S) = 0 := (appL A).map_zero

@[simp] theorem scale_sub (c : Fin 256 → Fq) (v w : Vec n S) : scale c (v - w) = scale c v - scale c w :=
  (scaleL c).map_sub v w
@[simp] theorem scale_zero (c : Fin 256 → Fq) : scale c (0 : Vec n S) = 0 := (scaleL c).map_zero

end Gyre.Unfiltered
