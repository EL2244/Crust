import Gyre.Async.Statement.Game.Values
open Common

namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L)

theorem sc_alg (a : Fq) : p.sc (algebraMap Fq L a) = a := by
  have : algebraMap Fq L a = a • p.K.basis ⟨0, p.K.dim_pos⟩ := by simp [Algebra.algebraMap_eq_smul_one]
  rw [this, Setup.sc, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

theorem ringMul_map {S T : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup T] [Module Fq T] (φ : S →ₗ[Fq] T) {n : ℕ}
    (a : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) : φ (Arith.ringMul a v j k) = Arith.ringMul a (φ ∘ v) j k := by
  simp [Arith.ringMul, map_sum, apply_ite φ]

theorem app_map {S T : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup T] [Module Fq T] (φ : S →ₗ[Fq] T) (B : Com)
    (v : Vec 14 S) (c) : φ (B.app v c) = B.app (φ ∘ v) c := by
  simp [Com.app, map_sum, ringMul_map]

theorem part_vec (B : Com) (lo len : ℕ) (r : Vec 14 Fq) (c : Fin 3584) :
    B.part lo len (vec (L := L) r) c = if c.1 < len then algebraMap Fq L (nth (B.app r) (lo + c)) else 0 := by
  simp only [Com.part, LinearMap.pi_apply]
  split_ifs with h
  · unfold nth
    split_ifs with h2
    · have e1 := app_map (LinearMap.applyₗ (R := Fq) (M₂ := L) (vec (L := L) r)) B
        (fun i => (LinearMap.proj (i : Fin 3584) : V L →ₗ[Fq] L)) ⟨lo + c, h2⟩
      have e2 := app_map (Algebra.linearMap Fq L) B r ⟨lo + c, h2⟩
      simp only [LinearMap.applyₗ_apply_apply, Algebra.linearMap_apply] at e1 e2
      rw [e1, e2]
      congr 1
      funext i
      simp [vec, nth]
    · simp
  · rfl

end Gyre.Async.Base
