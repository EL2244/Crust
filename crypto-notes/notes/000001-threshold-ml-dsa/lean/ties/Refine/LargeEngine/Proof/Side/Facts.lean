import Refine.LargeEngine.Proof.Side.Small
/-! # Bounds of the layout, and the groups of a state -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

/-- The bounds of a layout. -/
structure Capped (ρ : Ring) (L : Lay) (groups : ℕ) : Prop where
  block : ∀ l < L.blocks.length, 2 ≤ L.blocks[l]! ∧ L.blocks[l]! ≤ 8
  stay : (L.stay = 1 ∨ L.stay = 2) ∧ L.stay ≤ L.blocks.length ∧ L.blocks.length ≤ 20
  width : L.width ≤ degreeOf ρ
  sizes : groups < 2 ^ 35 ∧ L.stars < 2 ^ 35 ∧ L.each < 2 ^ 35
  fill : groups ≤ (L.blocks.take L.stay).prod * L.each
theorem capped [W : Fact Words64] {P : Plan} (h : Formed P) (ρ : Ring) : Capped ρ (layout P.steps.val ρ) (groupsIn ρ P.steps.val) := by
  obtain ⟨-, -, h1, -, h3, h4, h5, h6, h7, h8, h9, -⟩ := Build.layouts_holds W.out P ρ h.toShaped h.mass
  have := h.mass
  refine ⟨fun l hl => h1 _ (by rw [getElem!_pos _ l hl]; exact List.getElem_mem _), ⟨?_, h3, h4⟩, h5, by omega, h6⟩
  unfold layout; dsimp only; split <;> simp
theorem IsLay.blocks {x : check.layout.Layout} {L : Lay} (h : IsLay x L) :
    Are (fun (a : Usize) n => a.val = n) x.blocks.val L.blocks.length (L.blocks[·]!) := by
  rw [← h.2.2.2.2]
  exact ⟨by simp [nats], fun i hi => by simp [nats, hi]⟩
section
variable [Fact Words64] (a b : Usize)
theorem mul_is {n : ℕ} (e : a.val * b.val = n) (h : n < 2 ^ 63) : (a * b : Result Usize) ⦃ r => r.val = n ⦄ :=
  spec_mono (Usize.mul_spec (x := a) (y := b) (by rw [Calls.wide]; omega)) fun _ p => by omega
theorem add_is {n : ℕ} (e : a.val + b.val = n) (h : n < 2 ^ 63) : (a + b : Result Usize) ⦃ r => r.val = n ⦄ :=
  spec_mono (Usize.add_spec (x := a) (y := b) (by rw [Calls.wide]; omega)) fun _ p => by omega
omit [Fact Words64]
theorem sub_is (h : b.val ≤ a.val) : (a - b : Result Usize) ⦃ r => r.val = a.val - b.val ⦄ :=
  spec_mono (Usize.sub_spec (x := a) (y := b) h) fun _ p => by omega
theorem div_is (h : 0 < b.val) : (a / b : Result Usize) ⦃ r => r.val = a.val / b.val ⦄ :=
  spec_mono (Usize.div_spec a (y := b) (by omega)) fun _ p => p
theorem rem_is (h : 0 < b.val) : (a % b : Result Usize) ⦃ r => r.val = a.val % b.val ⦄ :=
  spec_mono (Usize.rem_spec a (y := b) (by omega)) fun _ p => p
theorem ceil_is (h : 0 < b.val) : core.num.Usize.div_ceil a b ⦃ r => r.val = upTo a.val b.val ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec a b h) fun _ p => p
theorem min_is : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
  by_cases h : b.val < a.val <;> simp [h] <;> omega
end
theorem lend_vec {α : Type} (v : alloc.vec.Vec α) : ∃ s back, lift (alloc.vec.Vec.deref_mut v) = ok (s, back) ∧ s.val = v.val ∧
    ∀ y : Slice α, (back y).val = y.val := ⟨_, _, rfl, rfl, fun _ => rfl⟩
theorem Are.of_image {α β γ : Type} {r : α → β → Prop} {l : List α} {m : List γ} {f : γ → β} (h : List.Forall₂ r l (m.map f)) (d : γ) :
    Are r l m.length fun i => f (m.getD i d) := by
  have := Are.of_forall h (f d)
  rw [List.length_map] at this
  exact this.congr fun i hi => by rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
theorem group_mem {ρ : Ring} (Z : Sided ρ) {i : ℕ} (h : i < Z.rows.groups.length) : Z.group i ∈ Z.rows.groups := by
  rw [Sided.group, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
variable {P : Plan} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}
theorem lefts (h : IsSide I P me test x Z) : Are I.group x.rows.left.val Z.rows.groups.length fun i => (Z.group i).1 :=
  Are.of_image h.left _
theorem rights (h : IsSide I P me test x Z) : Are I.group x.rows.right.val Z.rows.groups.length fun i => (Z.group i).2.1 :=
  Are.of_image h.right _
theorem weighs (h : IsSide I P me test x Z) : Are I.one x.rows.weights.val Z.rows.groups.length fun i => (Z.group i).2.2 :=
  Are.of_image h.weights _

end Refine.LargeEngine.Sides
