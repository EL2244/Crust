import Refine.MoulinMajorityFull.Proof.FieldExt
noncomputable section
namespace Refine.MoulinMajorityFull.Ext
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

variable {F : Type} {I : field.Scalar F} {m : ℕ} {D C : Usize} {d : ℕ} {K : Type} [_root_.Field K] [Algebra (ZMod m) K]

def elemOf (L : Laws I m) (hD : D.val = d) (co : K ≃ₗ[ZMod m] (Fin d → ZMod m)) (x : Array F D) : K := co.symm fun i => L.val (cel hD x i)
theorem cells_of (L : Laws I m) (hD : D.val = d) (co : K ≃ₗ[ZMod m] (Fin d → ZMod m)) {x : Array F D} (h : ∀ i, L.good (cel hD x i)) :
    Cells L hD x (co (elemOf L hD co x)) := fun i => ⟨h i, by simp [elemOf]⟩
theorem of_cells (L : Laws I m) (hD : D.val = d) (co : K ≃ₗ[ZMod m] (Fin d → ZMod m)) {x : Array F D} {y : K} (h : Cells L hD x (co y)) :
    (∀ i, L.good (cel hD x i)) ∧ elemOf L hD co x = y :=
  ⟨fun i => (h i).1, co.injective (funext fun i => by simp [elemOf, (h i).2])⟩
theorem eq_spec (L : Laws I m) (a b : field.Ext F D C) :
    field.Ext.Insts.CoreCmpPartialEqExt.eq I.corecmpPartialEqInst a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold field.Ext.Insts.CoreCmpPartialEqExt.eq
  rw [array_eq L]; simp
theorem ne_spec (L : Laws I m) (a b : field.Ext F D C) :
    (field.Ext.Insts.CoreCmpPartialEqExt D C I.corecmpPartialEqInst).ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄ := by
  simp [field.Ext.Insts.CoreCmpPartialEqExt, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    field.Ext.Insts.CoreCmpPartialEqExt.eq, array_eq L]
theorem clone_eq (L : Laws I m) (a : field.Ext F D C) : field.Ext.Insts.CoreCloneClone.clone I.coremarkerCopyInst.cloneInst a = ok a := by
  unfold field.Ext.Insts.CoreCloneClone.clone
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec I.coremarkerCopyInst.cloneInst a fun x _ => L.clone x)
  rw [e, ← h]; simp

def laws [NeZero d] (L : Laws I m) (hD : D.val = d) (hd : d ≤ 2 ^ 20) (hC : C.val < 2 ^ 20) (co : K ≃ₗ[ZMod m] (Fin d → ZMod m))
    (hmul : ∀ x y, co (x * y) = MoulinMajority.Run.folded' (C.val : ZMod m) (co x) (co y))
    (hone : ∀ k, co 1 k = if k = 0 then 1 else 0) : ElemLaws L (field.Ext.Insts.Moulin_majority_fullFieldElement D C I) K d where
  val := elemOf L hD co
  good x := ∀ i, L.good (cel hD x i)
  coords := co
  inj ha hb h := cel_ext hD fun i => L.inj (ha i) (hb i) (by simpa [elemOf] using congrArg (co · i) h)
  degree := by simp [field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE, hD]
  zero := spec_mono (zero_spec L hD) fun _ h => of_cells L hD co (by rwa [map_zero])
  one := by
    show field.Ext.Insts.Moulin_majority_fullFieldElement.one D C I ⦃ _ ⦄
    unfold field.Ext.Insts.Moulin_majority_fullFieldElement.one
    refine spec_bind L.one fun t ⟨t1, t2⟩ => spec_mono (of_spec L hD t t1) fun _ h => of_cells L hD co fun i => ?_
    rw [hone, ← t2]; exact h i
  add a b ha hb := spec_mono (add_spec L hD a b (cells_of L hD co ha) (cells_of L hD co hb)) fun _ h => of_cells L hD co (by rwa [map_add])
  sub a b ha hb := spec_mono (sub_spec L hD a b (cells_of L hD co ha) (cells_of L hD co hb)) fun _ h => of_cells L hD co (by rwa [map_sub])
  mul a b ha hb := spec_mono (mul_spec L hD hd hC a b (cells_of L hD co ha) (cells_of L hD co hb)) fun _ h => of_cells L hD co (by rwa [hmul])
  read values i h hv := spec_mono (at_spec L hD values i h) fun r hr =>
    ⟨fun c => by rw [hr c]; exact hv _ (List.getElem_mem _), fun c => by rw [← hr c]; simp [elemOf]⟩
  value w c h hw := by
    show Array.index_usize w c ⦃ _ ⦄
    rw [cel_index hD w c h, spec_ok]
    exact cells_of L hD co hw _
  values w hw := by
    show ok (Array.to_slice w) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨by rw [slice_val, w.property, hD], fun c => ?_⟩
    have e : (Array.to_slice w).val[c.val]'(by rw [slice_val, w.property, hD]; exact c.isLt) = cel hD w c := by simp [cel]
    rw [e]; exact cells_of L hD co hw c
  eq a b := eq_spec L a b
  clone a := clone_eq L a
end Refine.MoulinMajorityFull.Ext
