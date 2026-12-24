import Refine.StatelessKeygen.Proof.EngineProofFold
/-! # Values as elements of K -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP Halving Finset

@[step] theorem elements_spec (v : alloc.vec.Vec U32) (hv : Low v.val) : engine.elements v ⦃ r =>
    r.val.map elem = first (v.val.length / 16) (element ((vals v.val)[·]!)) ∧ ∀ x ∈ r.val, Low x.val ⦄ := by
  have d := degree
  have := v.property
  unfold engine.elements
  step as ⟨i1, e1⟩
  step as ⟨n, en⟩
  have en' : n.val = v.val.length / 16 := by simpa [d] using en
  have : engine.elements_loop ⟨0#usize, n⟩ v (alloc.vec.Vec.with_capacity extension.Fq16 i1) ⦃ r =>
      r.val.map elem = first n.val (element ((vals v.val)[·]!)) ∧ AllLow r.val ⦄ := by
    unfold engine.elements_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec extension.Fq16) =>
      r.val.map elem = first k (element ((vals v.val)[·]!)) ∧ AllLow r.val) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity, first], by simp [alloc.vec.Vec.with_capacity, AllLow]⟩ ?_ ?_
    · rintro i it it' r hi e ⟨er, lr⟩
      have lr' : r.val.length = i.val := by simpa using congrArg List.length er
      unfold engine.elements_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨c, ec⟩
      step as ⟨s, es⟩
      step with fq_from_values_spec s (fun x hx => hv x (by
        rw [es, List.slice] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))) as ⟨f, lf, ef⟩
      step as ⟨o, eo⟩
      refine ⟨_, rfl, ?_, eo ▸ lr.snoc lf⟩
      rw [eo, List.map_append, er, first_succ, List.map_singleton, ef, element]
      refine congrArg (fun x => _ ++ [x]) (K.mk_congr fun j hj => ?_)
      have : a.val = 16 * i.val := by rw [ea, d]
      have : s.val[j]! = v.val[16 * i.val + j]! := by
        rw [es]; simp_lists [this]
      rw [vals_get, this]
    · rintro it it' r e h
      unfold engine.elements_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with this as ⟨r, er, lr⟩
  rw [Stateless.vec_wipe]
  exact (spec_ok _).2 ⟨en' ▸ er, lr⟩

instance Halving.clears : Nunatak.Clears (nunatak_stateless.zeroize.Zeroize.Blanket extension.Fq16.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => by
    simp [zeroize.Zeroize.Blanket.zeroize, extension.Fq16.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]⟩

end Refine.StatelessKeygen
