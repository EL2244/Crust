import RobustTables.Statement.Joined.Whole
import RobustTables.Proof.Joined.RowsShape

/-! # Statements with joined products on the larger hand -/
noncomputable section
namespace RobustTables.Whole.Knit
open Common Finset Function Classical SeedEngine MoulinTables MoulinTables.Wire Firm Batch
open MoulinTables.Run (Frame)
open RobustTools (Checks Claim Quad Affine)
open RobustTools.Proof.Form (mem_mul mem_add)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party}
namespace Widening
section Plain
variable {J : Y.firm.Joint}
/-- The forms of degree one on the larger hand. -/
abbrev forms (J : Y.firm.Joint) (c : Ring) : Submodule (J.Y.carrier c) ((Whole.WireOf J c → J.Y.carrier c) → J.Y.carrier c) := Submodule.span _ (insert 1 (Set.range fun y u => u y))
theorem mem_wider {c : Ring} {φ} (h : φ ∈ Rowing.forms J c) : (fun v : Whole.WireOf J c → J.Y.carrier c => φ (v ∘ Sum.inl)) ∈ forms J c := by
  induction h using Submodule.span_induction with
  | mem φ h =>
    rcases h with e | ⟨y, e⟩
    · subst e; exact Submodule.subset_span (Set.mem_insert ..)
    · subst e; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨.inl y, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact mem_add h h'
  | smul k _ _ h => exact mem_mul k h
theorem affine_wider {c : Ring} {φ} (h : Affine (J := ℕ) (Rowing.forms J c) φ) : Affine (J := ℕ) (forms J c) (φ ∘ fun v => (v.1 ∘ Sum.inl, v.2)) :=
  let ⟨_, ha, l, e⟩ := h; ⟨_, mem_wider ha, l, fun _ _ => e _ _⟩
/-- A row, read on the larger hand. -/
def recast (c : Ring) (q : Quad ((J.WireOf c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) (J.Y.carrier c)) :
    Quad ((Whole.WireOf J c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) (J.Y.carrier c) :=
  let g (v : (Whole.WireOf J c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) := (v.1 ∘ Sum.inl, v.2)
  ⟨q.prods.map fun y => (y.1 ∘ g, y.2 ∘ g), q.rest ∘ g⟩
theorem all_wider (S : J.Statement) (c : Ring) : (Whole.wider (J := J) S c).all = (S c).all.map (Prod.map (recast c) id) := by
  rw [Claim.all, Claim.all, ← List.zipIdx_map, List.map_append]
  congr 2
  refine List.ext_getElem (by simp [Whole.wider]) fun i _ _ => ?_
  simp only [Whole.wider, List.getElem_mapIdx, List.getElem_map, Quad.less, recast, List.map_map]
  rfl
theorem products_wider (S : J.Statement) (r) : (Whole.wider (J := J) S r).products.length = (S r).products.length := by
  simp only [Rowing.length_products, Whole.wider, List.map_map, comp_def, List.length_map]
end Plain
/-- The rows of a statement on the larger hand are those of the statement, read on the larger hand. -/
theorem flat_wider {J : Y.firm.Knit} (S : J.Grouping) : flat C (wider S) = Whole.wider (Joint.flat C S) := funext fun c => by
  simp only [flat, Joint.flat, Groups.spread, Groups.Grouped.spread, wider, Whole.wider, List.map_map, Claim.mk.injEq, true_and, and_true]
  constructor <;> refine List.map_congr_left fun q _ => ?_ <;>
    simp only [comp_apply, Groups.Row.spread, List.map_append, Quad.mk.injEq, and_true, List.append_cancel_right_eq] <;>
    exact List.ext_getElem (by simp) fun i _ _ => by simp [comp_def]
theorem count_wider {J : Y.firm.Knit} (S : J.Grouping) (c : Ring) : (wider S c).count = (S c).count := by
  simp only [Knots.count_eq, wider, List.length_map, List.map_map, comp_def]
theorem allowed_wider {J : Y.firm.Knit} {S : J.Grouping} (h : Joint.Allowed C S) : Allowed C (wider S) ∧
    ∀ c, (flat C (wider S) c).all.length = (Joint.flat C S c).all.length ∧ (wider S c).count = (S c).count := by
  obtain ⟨valid, straight, deep, wide⟩ := h
  have e := flat_wider (C := C) S
  have rows (c : Ring) : (flat C (wider S) c).all.length = (Joint.flat C S c).all.length := by rw [e, all_wider, List.length_map]
  have plain (c : Ring) : (flat C (wider S) c).Plain ↔ (Joint.flat C S c).Plain := by
    simp only [RobustTools.Claim.Plain, ← List.length_eq_zero_iff (l := RobustTools.Claim.products _)]
    rw [e, products_wider]
  refine ⟨⟨fun c => ⟨(rows c).le.trans (valid c).1, ?_⟩, ?_, deep, fun c => ?_⟩, fun c => ⟨rows c, count_wider S c⟩⟩
  · have := (valid c).2
    by_cases z : (Joint.flat C S c).Plain
    · exact (if_pos ((plain c).2 z)).mpr ((if_pos z).mp this)
    · exact (if_neg (mt (plain c).1 z)).mpr (count_wider S c ▸ (if_neg z).mp this)
  · rw [e]
    intro r y hy
    rw [all_wider] at hy
    obtain ⟨q, h₁, rfl⟩ := List.mem_map.1 hy
    have := straight r q h₁
    refine ⟨fun z hz => ?_, affine_wider this.2⟩
    obtain ⟨z', h₂, rfl⟩ := List.mem_map.1 hz
    exact ⟨affine_wider (this.1 z' h₂).1, affine_wider (this.1 z' h₂).2⟩
  · rw [e]; simpa only [Whole.wider, List.length_map] using wide c
end Widening

theorem joinedWider : JoinedWider := fun _ _ _ _ _ _ => Widening.allowed_wider

end RobustTables.Whole.Knit
