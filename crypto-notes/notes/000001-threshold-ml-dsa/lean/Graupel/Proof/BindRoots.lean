import Graupel.Proof.Ring
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Polynomial

variable {B : Type} [CommRing B]

variable [IsDomain B] [NeZero ((39424 : ℕ) : B)]
theorem aeval_iff (r : B) : aeval r (minpoly ℤ RingOk.power.gen) = 0 ↔ IsPrimitiveRoot r 39424 := by
  rw [RingOk.minpoly_gen, aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
def homEquiv : (RingOk →+* B) ≃ primitiveRoots 39424 B where
  toFun φ := ⟨φ RingOk.power.gen, (mem_primitiveRoots (by norm_num)).2 ((aeval_iff _).1 (RingOk.power.liftEquiv φ.toIntAlgHom).2)⟩
  invFun r := (RingOk.power.lift r.1 ((aeval_iff _).2 ((mem_primitiveRoots (by norm_num)).1 r.2))).toRingHom
  left_inv φ := congrArg AlgHom.toRingHom (RingOk.power.algHom_ext (g := φ.toIntAlgHom) (RingOk.power.lift_gen _ _))
  right_inv r := Subtype.ext (RingOk.power.lift_gen r.1 ((aeval_iff _).2 ((mem_primitiveRoots (by norm_num)).1 r.2)))
theorem homEquiv_apply (φ : RingOk →+* B) : (homEquiv φ : B) = φ RingOk.gen := congrArg φ RingOk.power_gen
instance : Fintype (RingOk →+* B) := Fintype.ofEquiv _ homEquiv.symm
theorem card_hom {r : B} (h : IsPrimitiveRoot r 39424) : Fintype.card (RingOk →+* B) = 15360 := by
  rw [Fintype.card_congr homEquiv, Fintype.card_coe, h.card_primitiveRoots, RingOk.totient_eq]
theorem exists_hom {x y z : B} (hx : IsPrimitiveRoot x 512) (hy : IsPrimitiveRoot y 7) (hz : IsPrimitiveRoot z 11) :
    ∃ φ : RingOk →+* B, φ RingOk.X = x ∧ φ RingOk.zeta7 = y ∧ φ RingOk.zeta11 = z := by
  set φ := homEquiv.symm ⟨x * y * z, (mem_primitiveRoots (by norm_num)).2 (prim_three hx hy hz)⟩
  have h : φ RingOk.gen = x * y * z := by rw [← homEquiv_apply, Equiv.apply_symm_apply]
  have e := three_pow hx.pow_eq_one hy.pow_eq_one hz.pow_eq_one
  exact ⟨φ, by rw [← RingOk.gen_pow.1, map_pow, h, e.1], by rw [← RingOk.gen_pow.2.1, map_pow, h, e.2.1],
    by rw [← RingOk.gen_pow.2.2, map_pow, h, e.2.2]⟩

end Graupel.Proof.Bind
