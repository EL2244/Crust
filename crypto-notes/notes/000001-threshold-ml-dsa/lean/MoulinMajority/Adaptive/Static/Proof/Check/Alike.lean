-- Counterpart under static corruption: `MoulinMajority.Proof.Check.Alike`.
import Moulin.Proof.Majority.Check.Affine
import MoulinMajority.Adaptive.Static.Proof.Check.Roots
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)

def Plan.Off (P : Plan) (u u' : Dealt) : Prop := ∀ b k, ¬ P.InCheck b k → u' b k = u b k

theorem mem_prods {l : List OpenedRelation} {z : ℕ × (Affine × Affine)} (hz : z ∈ prods l) : ∃ y ∈ l, z.2 ∈ y.1.1 := by
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
  exact ⟨y.1, List.fst_mem_of_mem_zipIdx hy, hq⟩

variable {P : Plan} {l : List OpenedRelation} (hl : P.Reads l) (r₀ : Kp) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
include hl in
theorem Plan.weighed_congr {u u' : Dealt} (hu : P.Off u u') : combined (read u') r₀ l = combined (read u) r₀ l := by
  have hp {n : ℕ} {z : ℕ × (Affine × Affine)} (e : (prods l)[n]? = some z) : P.Outside z.2.1 ∧ P.Outside z.2.2 := by
    obtain ⟨y, hy, hq⟩ := mem_prods (List.mem_of_getElem? e)
    exact (hl y hy).1 _ hq
  simp only [combined, InnerProduct.mk.injEq]
  refine ⟨funext fun n => ?_, funext fun n => ?_, ?_⟩
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, read, (hp e).1 u u' hu]
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, read, (hp e).2 u u' hu]
  · refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    simp only [read, (hl y.1 (List.fst_mem_of_mem_zipIdx hy)).2 u u' hu]
include hl in
theorem Plan.Met.congr {u u' : Dealt} (hu : P.Off u u') : Met u' l ↔ Met u l := by
  refine forall₂_congr fun y hy => ?_
  have e : onPoints (read u') y.1 = onPoints (read u) y.1 := by
    simp only [onPoints, read, (hl y hy).2 u u' hu]
    exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun p hp => by
      rw [((hl y hy).1 p hp).1 u u' hu, ((hl y hy).1 p hp).2 u u' hu]))
  rw [e]

variable {v v' : Dealt} (h : P.Alike v v')
include h in
theorem Plan.Alike.mask2 (m : ℕ) (hm : m < 2 * P.k1 - 2) : P.mask2 v' m = P.mask2 v m := by
  have := h.2 (3 + m) (by omega) (by unfold Plan.quads; omega)
  rwa [show 8 * (3 + m) = 24 + 8 * m by omega] at this
include h in
theorem Plan.Alike.mask4 (m : ℕ) (hm : m < 2 * P.k2) : P.mask4 v' m = P.mask4 v m := by
  have := h.2 (2 * P.k1 + 3 + m) (by omega) (by unfold Plan.quads; omega)
  rwa [show 8 * (2 * P.k1 + 3 + m) = 16 * P.k1 + 24 + 8 * m by omega] at this
include h in
theorem Plan.Alike.front : P.x₀ v' = P.x₀ v ∧ P.y₀ v' = P.y₀ v := by
  have : 0 < P.k1 := Nat.two_pow_pos _
  have hx := h.2 (2 * P.k1 + 1) (by omega) (by unfold Plan.quads; omega)
  have hy := h.2 (2 * P.k1 + 2) (by omega) (by unfold Plan.quads; omega)
  rw [show 8 * (2 * P.k1 + 1) = 16 * P.k1 + 8 by omega] at hx
  rw [show 8 * (2 * P.k1 + 2) = 16 * P.k1 + 16 by omega] at hy
  exact ⟨hx, hy⟩
include hl h in
theorem Plan.Alike.claim1 : MoulinMajority.Adaptive.claim1 v' l r₀ = MoulinMajority.Adaptive.claim1 v l r₀ := Plan.weighed_congr hl r₀ h.1
include hl h in
theorem Plan.Alike.field2 (m : ℕ) (hm : m < 2 * P.k1 - 2) : P.field2 v' l r₀ m = P.field2 v l r₀ m := by
  simp only [Plan.field2, Fold.masked, h.claim1 hl r₀, h.mask2 m hm]
variable (hS : P.Sized)
include hl hS h in
theorem Plan.Alike.claim3 : P.claim3 v' l r₀ τ₂ r₁ = P.claim3 v l r₀ τ₂ r₁ := by
  rw [Plan.claim3, Plan.claim3, h.claim1 hl r₀, h.front.1, h.front.2,
    Aff.folded_masks P.second hS.2.1.1 _ h.mask2]
include hl hS h in
theorem Plan.Alike.field4 (m : ℕ) (hm : m < 2 * P.k2) : P.field4 v' l r₀ τ₂ r₁ m = P.field4 v l r₀ τ₂ r₁ m := by
  simp only [Plan.field4, Fold.masked, h.claim3 hl r₀ τ₂ r₁ hS, h.mask4 m hm]
include hl hS h in
theorem Plan.Alike.claim5 : P.claim5 v' l r₀ τ₂ r₁ τ₄ r₂ = P.claim5 v l r₀ τ₂ r₁ τ₄ r₂ := by
  rw [Plan.claim5, Plan.claim5, h.claim3 hl r₀ τ₂ r₁ hS,
    Aff.folded_masks P.fourth hS.2.2.1.1 _ fun m hm => h.mask4 m (by
      change m < 2 * (P.k2 + 1) - 2 at hm; omega)]
include hl hS h in
theorem Plan.Alike.bad : P.Bad0 v' l = P.Bad0 v l ∧ P.Bad1 v' l r₀ τ₂ = P.Bad1 v l r₀ τ₂ ∧
    P.Bad2 v' l r₀ τ₂ r₁ τ₄ = P.Bad2 v l r₀ τ₂ r₁ τ₄ := by
  have h1 (r : Kp) : P.gap1 v' l r = P.gap1 v l r := by rw [Plan.gap1, Plan.gap1, h.claim1 hl r]
  have h3 (r : Kp) : P.gap3 v' l r₀ τ₂ r = P.gap3 v l r₀ τ₂ r := by rw [Plan.gap3, Plan.gap3, h.claim3 hl r₀ τ₂ r hS]
  have h5 (r : Kp) : P.gap5 v' l r₀ τ₂ r₁ τ₄ r = P.gap5 v l r₀ τ₂ r₁ τ₄ r := by
    rw [Plan.gap5, Plan.gap5, h.claim5 hl r₀ τ₂ r₁ τ₄ r hS]
  refine ⟨?_, ?_, ?_⟩ <;> ext r
  · simp only [Plan.Bad0, mem_filter, h1, Plan.Met.congr hl h.1]
  · simp only [Plan.Bad1, mem_filter, h1, h3]
  · simp only [Plan.Bad2, mem_filter, h3, h5]
end MoulinMajority.Adaptive
