import Mathlib
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.OutputPoly
import Gyre.Async.Proof.Model.WholeK
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Opening Classical

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem wire_ctx {c c' : Ctx K A P} (h1 : c'.circ.rows = c.circ.rows) (h2 : c'.I = c.I) (h3 : c'.circ.pack = c.circ.pack)
    (s ys Ds pt) : c'.wire .none s ys Ds pt = c.wire .none s ys Ds pt := by
  funext w
  cases w <;> simp only [Ctx.wire, Ctx.rowVal, h1, h2, h3]
theorem getD_mapIdx (l : List A) (g : ℕ → A → A) (m : ℕ) :
    (l.mapIdx g).getD m 0 = if m < l.length then g m (l.getD m 0) else 0 := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]
theorem preVals_poly (c : Ctx K A P) {s η vals k} (hk : c.circ.mode s η k = .mul) {X : ℕ → Wire → A} (hX : IsPoly K s.f X)
    (m : ℕ) : IsPoly K (2 * s.f) fun j => (c.preVals s η vals k (X j)).getD m 0 := by
  refine polyList_getD ?_ m
  simp only [Ctx.preVals, if_pos hk]
  refine polyList_ofMap _ fun p _ => IsPoly.sub ?_ ((Output.isPoly_ev _ (Output.isPoly_onFirst hX)).mono (by omega))
  rw [two_mul]
  exact isPoly_mul (Output.isPoly_ev _ (Output.isPoly_onFirst hX)) (Output.isPoly_ev _ (Output.isPoly_onFirst hX))
theorem part_map (T : A →ₗ[K] A) (G : List ℕ) (y : ℕ → A) (p : ℕ → ℕ → A) (h : ℕ) :
    T (part G y p h) = part G (fun l => T (y l)) (fun i l => T (p i l)) h := by
  simp only [part, map_sub, map_add, map_list_sum, List.map_map, Function.comp_def]
theorem parts_flat (c : Ctx K A P) (s : Sid P A) {C : List ℕ} {n : ℕ} {V V' : ℕ → List A} (st : Step) {ds : List ℕ}
    (hds : Positions c.I.N ds) (hm : 2 * s.f + 1 ≤ ds.length) (hV : Whole.Lists K s.f C n V V') (T : A →ₗ[K] A)
    (h1 : ∀ j v, T ((V j).getD v 0) = (V j).getD v 0) (h2 : ∀ j v, T ((V' j).getD v 0) = (V' j).getD v 0) :
    ∃ π : ℕ → ℕ → ℕ → A, (∀ v i l, i ∈ C ∨ l ∈ C → π v i l = 0) ∧ (∀ v i l, π v i l ∈ Set.range T) ∧
      ∀ p p' : Step → ℕ → ℕ → ℕ → A, p' st = p st + π → ∀ k key, ∀ h ∈ groupOf s.f ds k,
        (withPads c p').partVals .none s st ds k h (V' h) key = (withPads c p).partVals .none s st ds k h (V h) key := by
  obtain ⟨π, h0, hπ⟩ := parts_shift c s st hds hm hV
  refine ⟨fun v i l => T (π v i l), fun v i l h => (congrArg T (h0 v i l h)).trans (map_zero _), fun _ _ _ => ⟨_, rfl⟩,
    fun p p' hp k key h hh => ?_⟩
  have e := hπ 0 (fun _ => π) (zero_add _).symm k key h hh
  rw [partVals_eq _ s st ds k h V', partVals_eq _ s st ds k h V, hV.len, hV.len'] at e ⊢
  refine List.map_congr_left fun v hv => ?_
  have e := congrArg T (List.map_inj_left.1 e v hv)
  have q1 : padsOf (withPads c p') s st key v = p st v + fun i l => T (π v i l) := congrFun hp v
  have q2 : padsOf (withPads c p) s st key v = p st v + 0 := (add_zero _).symm
  have q3 : padsOf (withPads c fun _ => π) s st key v = π v := rfl
  have q4 : padsOf (withPads c 0) s st key v = 0 := rfl
  rw [q3, q4, part_map, part_map] at e
  simp only [map_smul, h1, h2, Pi.zero_apply, map_zero] at e
  have a1 := part_add (groupOf s.f ds k) 0 (fun h' => c.I.w (groupOf s.f ds k) h' 0 • (V' h').getD v 0) (p st v)
    (fun i l => T (π v i l)) h
  have a2 := part_add (groupOf s.f ds k) 0 (fun h' => c.I.w (groupOf s.f ds k) h' 0 • (V h').getD v 0) (p st v) 0 h
  rw [zero_add] at a1 a2
  rw [q1, q2]
  exact a1.trans ((congrArg _ e).trans a2.symm)
theorem weighted_in (S : Subalgebra K A) {w : ℕ → A} {xs : List A} (hw : ∀ t, w t ∈ S) (hx : ∀ t, xs.getD t 0 ∈ S) :
    weighted w xs ∈ S := by
  refine list_sum_mem fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  have e := List.mem_zipIdx_iff_getElem?.1 hz
  have := hx z.2
  rw [List.getD_eq_getElem?_getD, e] at this
  exact mul_mem (hw _) this
end General

end Gyre.Async.Base
