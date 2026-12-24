import NistP.GoSmall.Trace.Link.Served
import NistP.GoSmall.Asm.Planes
import NistP.GoSmall.Asm.PlanesTurns
import NistP.GoSmall.Asm.ScanPlanes
import NistP.GoSmall.Asm.PlanesFine
import NistP.GoSmall.Check.VectorPairs
/-! # The field planes -/
namespace NistP.GoSmall.Trace.Link
open Isa

def planesAbi (u : String) : Asm.Abi := if u = "scan" then Asm.scanAbi else if u = "sum" ∨ u = "move" then { a64 := false } else { a64 := false, guard := true, below := 24 }

/-- STATUS: for P-384 in planes (IFMA), the relations `unit` and `look` are those of the units. -/
theorem planes384_served : Served (planes false) params384.p Asm.ifma planesAbi := fun env hl =>
  ⟨by simp only [planes, List.forall_mem_cons]; exact ⟨named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.mul384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.wide384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.sum384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.move384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Planes.double384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Planes.steps384_ok hl), nofun⟩,
    named (P := (Asm.Looks env _ · _ _ _)) (Asm.scan384_ok hl)⟩

/-- STATUS: for P-521 in planes (IFMA), the relations `unit` and `look` are those of the units. -/
theorem planes521_served : Served (planes true) params521.p Asm.ifma planesAbi := fun env hl =>
  ⟨by simp only [planes, List.forall_mem_cons]; exact ⟨named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.mul521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.wide521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.sum521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.move521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Planes.double521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Planes.steps521_ok hl), nofun⟩,
    named (P := (Asm.Looks env _ · _ _ _)) (Asm.scan521_ok hl)⟩

theorem planes_inside (big) (u l t) (e : (planes big).task u (fun _ => 0) l = some t) : u ∈ (planes big).units ∧ l.length ≤ 16 := by
  simp only [planes, Planes.task, Planes.blocks] at e ⊢
  split at e <;> (try split_ifs at e) <;> cases e <;> simp [*]

theorem planes_total {big p} [Fact p.Prime] (S : Served (planes big) p Asm.ifma planesAbi) (g0 : ((planes big).scale : ZMod p) ≠ 0) : Total (planes big) p := by
  have f := planes_fine big
  have unit := S.unit f (by cases big <;> decide) (by simp) (by cases big <;> decide) (by cases big <;> decide) (planes_inside big)
  have one (c) (k : ℕ) (h : (((planes big).read (.ofNat 64 k :: .replicate ((planes big).planes - 1) 0)).zip ((planes big).range c)).all (fun x => x.2.1 ≤ x.1 && x.1 ≤ x.2.2)) (hk : k < 2) :
      (planes big).Holds p c (.ofNat 64 k :: .replicate ((planes big).planes - 1) 0) ((planes big).scale * k) := by
    refine ⟨by cases big <;> rfl, List.forall₂_iff_zip.2 ⟨((f.ranges c).1.trans (by cases big <;> rfl)).symm, fun m => by simpa using List.all_eq_true.1 h _ m⟩, ?_⟩
    cases big <;> interval_cases k <;> simp [planes, Vector.read, List.replicate, List.range_succ]
  have all : ∀ v, ∃ z, (planes big).Holds p 17 z v := by
    cases big <;> exact full unit (u := "sum") (l := [0, 4, 8, 1, 0]) rfl (by decide) rfl rfl
      (fun _ _ => holds_mono f (by decide +kernel)) (by simpa using one _ 0 (by decide +kernel) (by decide)) (one _ 1 (by decide +kernel) (by decide)) (by simpa using g0)
  refine ⟨unit, fun _ c hc v => (all v).imp fun _ => holds_mono f (by revert c; cases big <;> decide +kernel), fun len off n l s e x hx => ?_, nofun⟩
  simp only [planes, Planes.scan] at e ⊢
  generalize (if big then _ else 8) = L at e ⊢
  split at e <;> (try split_ifs at e) <;> cases e <;> simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx <;> casesm* _ ∨ _, ∃ _, _, _ ∧ _ <;> subst_vars <;>
    simp [Planes.el, inPlanes]

theorem total_planes384 : Total (planes false) P384.p := planes_total planes384_served (by simp [planes])
theorem total_planes521 : Total (planes true) P521.p := planes_total planes521_served (by simp [planes])

end NistP.GoSmall.Trace.Link
