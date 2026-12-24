import Refine.LargeEngine.Proof.Side.Take.Groups
/-! # The sizes between the steps of a fold -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {ρ : Ring} {P : Plan} {pts : List Vector} {Z : Sided ρ} {n g : ℕ} {f : Prop} {w : List (Chk ρ)}

/-- At most n whole entries and g groups. If f holds, the weights of level 0 stand. -/
structure Mid (P : Plan) (Z : Sided ρ) (n g : ℕ) (f : Prop) : Prop where
  values : Z.values.length = P.terms.slots.val * coords ρ
  entries : Z.y.length = Z.s.length ∧ 1 ≤ Z.s.length ∧ Z.s.length ≤ n
  extra : Z.extra.length = 2 ∧ ∀ x ∈ Z.extra, x.2.1 < Z.s.length
  groups : Z.rows.groups.length = g ∧ ∀ x ∈ Z.rows.groups, x.1.count = (layout P.steps.val ρ).width ∧ x.2.1.count = x.1.count
  sets : (∀ x ∈ Z.rows.sets, SetOk P ρ x.1 x.2.1) ∧ (Z.rows.sets.map fun x => x.1.period.val * x.1.runs.val).sum = (layout P.steps.val ρ).stars
  first : f → Z.first.length = (layout P.steps.val ρ).blocks[0]!

theorem Mid.fold (h : Mid P Z n g f) (hw : 0 < w.length) : Mid P (Z.fold w) n g f := by
  have := h.entries
  have := upTo_le Z.s.length hw
  have pos := upTo_pos hw (a := Z.s.length) (by omega)
  refine { h with entries := by simp [Sided.fold]; omega, extra := ⟨by simpa [Sided.fold] using h.extra.1, fun x hx => ?_⟩ }
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simpa [Sided.fold] using Nat.mod_lt _ pos
theorem Mid.spreadStars (h : Mid P Z n g f) (hw : 0 < w.length) (e : w.length = (layout P.steps.val ρ).blocks[0]!) :
    Mid P (Z.spreadStars P pts w) (n + (layout P.steps.val ρ).stars) g True := by
  have := h.entries
  have := upTo_le (layout P.steps.val ρ).stars hw
  refine { h with entries := by simp [Sided.spreadStars]; omega, extra := ⟨h.extra.1, fun x hx => ?_⟩, first := fun _ => e }
  have := h.extra.2 x hx
  simp [Sided.spreadStars]; omega
theorem Mid.weigh (h : Mid P Z n g f) (l : ℕ) : Mid P (Z.weigh P l w) n g f := by
  refine { h with groups := ⟨by simpa [Sided.weigh] using h.groups.1, fun x hx => ?_⟩ }
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
  exact h.groups.2 Z.rows.groups[i] (List.getElem_mem hi)
theorem Mid.spreadGroups (h : Mid P Z n g f) :
    Mid P (Z.spreadGroups P w) (n + (layout P.steps.val ρ).each * (layout P.steps.val ρ).width) 0 f := by
  have := h.entries
  refine { h with
    entries := by simp [Sided.spreadGroups, flatMap_range]; omega
    extra := ⟨h.extra.1, fun x hx => ?_⟩, groups := ⟨rfl, fun _ hx => absurd hx List.not_mem_nil⟩ }
  have := h.extra.2 x hx
  simp [Sided.spreadGroups]; omega
theorem Mid.mono (h : Mid P Z n g f) {n' g' : ℕ} {f' : Prop} (hn : n ≤ n') (hg : g = g') (hf : f' → f) : Mid P Z n' g' f' :=
  { h with entries := ⟨h.entries.1, h.entries.2.1, h.entries.2.2.trans hn⟩, groups := hg ▸ h.groups, first := fun x => h.first (hf x) }

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty))
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I] {d : Slice base.Data} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)}
include K
theorem stars_step (c : Scene P d pts me test ρ) (h : IsSide I P me test x Z) (m : Mid P Z n g f) (hn : n < 2 ^ 50) (a : alloc.vec.Vec L)
    (ha : List.Forall₂ I.one a.val w) (hw : 0 < w.length) : (do
      let y ← check.side.Side.spread_stars C x P d a.deref
      let v ← alloc.vec.CloneVec.clone C.SingleInst.coremarkerCopyInst.cloneInst a
      ok { y with first := v }) ⦃ x' => IsSide I P me test x' (Z.spreadStars P pts w) ⦄ := by
  have := m.entries
  have hy := Are.of_forall h.y 0
  rw [this.1] at hy
  refine spec_bind (spread_stars_spec C c.data c.stands ⟨h.sets, m.sets.1, m.sets.2, (bounded c.formed ρ).stars⟩ _ h.names.2.2.2.1 (by omega) hw
    (by rw [deref_val]; exact Are.of_forall ha 0) (Are.of_forall h.s 0) hy h.room) ?_
  rintro _ ⟨s, y, r, rfl, p1, p2, p3⟩
  rw [← this.1] at p2
  refine spec_bind (Check.ones_clone_spec C a) ?_
  rintro _ rfl
  exact (spec_ok _).2 { h with s := p1.forall_grown, y := p2.forall_grown, first := ha, room := p3 }
theorem groups_step (B : Bounded P ρ (layout P.steps.val ρ)) (h : IsSide I P me test x Z) (m : Mid P Z n g f) (hn : n < 2 ^ 50) (a : Slice L)
    (ha : List.Forall₂ I.one a.val w) (hw : w.length ≤ 64) :
    check.side.Side.spread_groups C x a ⦃ x' => IsSide I P me test x' (Z.spreadGroups P w) ⦄ := by
  have := m.entries
  have hy := Are.of_forall h.y 0
  obtain ⟨e1, -, -, e2, -⟩ := id h.names.2.2
  rw [this.1] at hy
  refine spec_mono (spread_groups_spec C h a (Are.of_forall ha 0) hw (e2 ▸ B.each) (e1 ▸ B.width) (e1 ▸ m.groups.2) (by omega)
    (Are.of_forall h.s 0) hy) ?_
  rintro _ ⟨s, y, r, rfl, p1, p2, p3⟩
  rw [← this.1] at p2
  rw [e1, e2] at p1 p2
  exact { h with s := p1.forall_joined, y := p2.forall_joined, left := .nil, right := .nil, weights := .nil, room := p3 }

end Refine.LargeEngine.Sides.Fold
