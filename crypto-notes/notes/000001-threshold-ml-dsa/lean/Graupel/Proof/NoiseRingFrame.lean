import Graupel.Proof.NoiseRingOrbit
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Function Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11 basis)
open Graupel.Proof.Bind (frame_zeta frame_X)

theorem hom_elt (σ : Emb) (v : Parts) :
    σ (RingSk.element v) = ∑ k : Fin 4 × Fin 15360, σ (RingSk.zeta5 ^ 2 ^ k.1.val * RingSk.ofOk (basis k.2)) * (v k.1 k.2 : ℂ) := by
  rw [elt_parts, map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [RingOk.element, map_sum, mul_sum, zsmul_eq_mul, map_mul, map_intCast]
  exact sum_congr rfl fun k _ => by ring
theorem frame_basis : Bind.Frame (fun (σ : Emb) (k : Fin 4 × Fin 15360) => σ (RingSk.zeta5 ^ 2 ^ k.1.val * RingSk.ofOk (basis k.2)))
    256 (256 * 385) := by
  refine Bind.Frame.of_comp emb_bijective ((Equiv.refl _).prodCongr RingOk.place) ?_
  have := (frame_zeta (g := 2) (n := 4) (unitRoot_prim (by norm_num)) (by decide)).prod
    (((frame_zeta (g := 3) (n := 6) (unitRoot_prim (by norm_num)) (by decide)).prod
    (frame_zeta (g := 2) (n := 10) (unitRoot_prim (by norm_num)) (by decide)) (by norm_num) (by norm_num)).prod
    (frame_X (unitRoot_prim (by norm_num))) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  convert this using 1
  · funext t ⟨c, ⟨a, b⟩, i⟩
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, RingOk.basis_place, map_mul, map_pow, emb5, embX, emb7,
      emb11, point]
    ring
  · norm_num
  · norm_num
theorem frame_held : Frame := fun v => by
  have := frame_basis fun k => v k.1 k.2
  have e : size v ^ 2 = ∑ k : Fin 4 × Fin 15360, (v k.1 k.2 : ℝ) ^ 2 :=
    (Real.sq_sqrt (by positivity)).trans (Fintype.sum_prod_type' _).symm
  simpa only [hom_elt, e, Complex.norm_intCast, sq_abs] using this
theorem ring_held : Noise.Ring := ⟨card_held, autos_held, abelian_held, spread_held, orbit_held, frame_held⟩
end Graupel.Proof.Noise
