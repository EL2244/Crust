import Refine.GlazeSamples.Statement.Wide
import Refine.MoulinUnaided.Proof.CoreField
/-! # Sums and multiples in K -/
noncomputable section
namespace Refine.GlazeSamples.Quintic.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_zero)
open Glaze (F)

theorem zero : IsK field.K.ZERO 0 := fun i => by
  unfold field.K.ZERO; fin_cases i <;> exact fp_zero
theorem turns {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) field.K)) (get : σ → field.K) (J : σ → Prop) (s : σ) (w : Fin 5 → F) (h0 : J s)
    (hs : ∀ (i : Usize) (hi : i.val < 5) it it' t, nextOf it = ok (some i, it') → J t → (get t).val[i.val]! = (get s).val[i.val]! →
      body (it, t) ⦃ r => ∃ t' v, r = .cont (it', t') ∧ J t' ∧ get t' = (get t).set i v ∧ Word v (w ⟨i.val, hi⟩) ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) ⦃ r => r = .done (get t) ⦄) :
    loop body (⟨0#usize, 5#usize⟩, s) ⦃ r => IsK r w ⦄ := by
  refine index_loop body (fun k t => J t ∧ (∀ j : Fin 5, j.val < k → Word (get t).val[j.val]! (w j)) ∧ ∀ j, k ≤ j → (get t).val[j]! = (get s).val[j]!) _ _ _ s (by simp)
    ⟨h0, fun j h => by simp at h, fun _ _ => rfl⟩ ?_ fun it it' t e h => spec_mono (hd it it' t e) fun r hr => ⟨_, hr, fun j => h.2.1 j j.2⟩
  rintro i it it' t hi e ⟨j0, h1, h2⟩
  refine spec_mono (hs i hi it it' t e j0 (h2 _ le_rfl)) ?_
  rintro _ ⟨t', v, rfl, j1, g, hv⟩
  have hl : i.val < (get t).val.length := by have : (get t).val.length = 5 := (get t).property; have : i.val < 5 := hi; omega
  refine ⟨_, rfl, j1, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [g]
  · by_cases c : j.val = i.val
    · obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext c
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
    · rw [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]; exact h1 j (by omega)
  · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i.val ≠ j by omega)] using h2 j (by omega)
theorem cell {a : field.K} {v} (h : IsK a v) (i : Usize) (hi : i.val < 5) {t : field.K} (e : t.val[i.val]! = a.val[i.val]!) :
    Array.index_usize t i ⦃ r => Word r (v ⟨i.val, hi⟩) ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, ← getElem!_pos t.val i.val (by simpa using hi), e]; exact h ⟨i.val, hi⟩
theorem scale {a v x u} (ha : IsK a v) (hx : Word x u) : field.K.scale a x ⦃ r => IsK r fun i => v i * u ⦄ := by
  refine turns _ id (fun _ => True) a _ trivial (fun i hi it it' t e _ g => ?_) fun it it' t e => ?_ <;> simp only [field.K.scale_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · refine spec_bind (cell ha i hi g) fun f hf => spec_bind (fp_mul hf hx) fun y hy => ?_
    step as ⟨z, hz⟩
    exact ⟨z, y, rfl, hz, hy⟩
  · exact (spec_ok _).2 rfl
theorem add {a b v w} (ha : IsK a v) (hb : IsK b w) : field.K.Insts.CoreOpsArithAddKK.add a b ⦃ r => IsK r (v + w) ⦄ := by
  refine turns _ (·.1) (·.2 = b) (a, b) _ rfl (fun i hi it it' t e ec g => ?_) fun it it' t e => ?_ <;>
    simp only [field.K.Insts.CoreOpsArithAddKK.add_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · refine spec_bind (cell ha i hi g) fun f hf => spec_bind (cell hb i hi (t := t.2) (by rw [ec])) fun f1 h1 => spec_bind (fp_add hf h1) fun y hy => ?_
    step as ⟨z, hz⟩
    exact ⟨_, y, rfl, ec, hz, hy⟩
  · exact (spec_ok _).2 rfl
theorem sub {a b v w} (ha : IsK a v) (hb : IsK b w) : field.K.Insts.CoreOpsArithSubKK.sub a b ⦃ r => IsK r (v - w) ⦄ := by
  refine turns _ (·.1) (·.2 = b) (a, b) _ rfl (fun i hi it it' t e ec g => ?_) fun it it' t e => ?_ <;>
    simp only [field.K.Insts.CoreOpsArithSubKK.sub_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · refine spec_bind (cell ha i hi g) fun f hf => spec_bind (cell hb i hi (t := t.2) (by rw [ec])) fun f1 h1 => spec_bind (fp_sub hf h1) fun y hy => ?_
    step as ⟨z, hz⟩
    exact ⟨_, y, rfl, ec, hz, hy⟩
  · exact (spec_ok _).2 rfl
theorem same {a b : field.K} {v w} (ha : IsK a v) (hb : IsK b w) : a = b ↔ v = w := by
  refine ⟨fun e => funext fun i => ZMod.val_injective _ ((ha i).symm.trans (e ▸ hb i)), fun e => Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h h' => ?_)⟩
  have l : i < 5 := by simpa using h
  have x : Word a.val[i]! _ := ha ⟨i, l⟩; have y : Word b.val[i]! _ := hb ⟨i, l⟩
  rw [getElem!_pos a.val i h] at x; rw [getElem!_pos b.val i h'] at y
  exact UScalar.eq_of_val_eq (x.trans (e ▸ y.symm))

end Refine.GlazeSamples.Quintic.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Refine.GlazeSamples.Quintic in
theorem Refine.GlazeSamples.Quintic.claim : Refine.GlazeSamples.Quintic.Claim where
  zero := Own.zero
  default := by
    unfold field.K.Insts.CoreDefaultDefault.default
    simp [core.default.DefaultArray.default, moulin_core.field.Fp.Insts.CoreDefaultDefault.default]
    intro i; fin_cases i <;> rfl
  of := fun h => (spec_ok _).2 fun i => by fin_cases i <;> first | exact h | exact Refine.MoulinUnaided.fp_zero
  scale := Own.scale
  add := Own.add
  sub := Own.sub
  neg := fun h => spec_mono (Own.sub Own.zero h) fun r hr => by rwa [zero_sub] at hr
  eq := fun {a b v w} ha hb => by
    obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec moulin_core.field.Fp.Insts.CoreCmpPartialEqFp a.to_slice b.to_slice
      fun x y => by simp [core.cmp.PartialEq.ne.default, moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq])
    unfold field.K.Insts.CoreCmpPartialEqK.eq
    rw [show core.array.equality.PartialEqArray.eq moulin_core.field.Fp.Insts.CoreCmpPartialEqFp a b = ok r by
      rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq], spec_ok, h, ← Own.same ha hb, Slice.eq_iff]
    exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
