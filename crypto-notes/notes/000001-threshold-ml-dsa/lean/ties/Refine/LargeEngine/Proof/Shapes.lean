import Refine.LargeEngine.Proof.Supply.Results
import Refine.LargeEngine.Proof.Ordered.Runs
import Refine.LargeEngine.Proof.Chose.Shapes
/-! Planes, lanes and lengths of what supply and places give. -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std large_engine Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)

theorem deal_shape {t me code count first s y} (hp : Pool.Ok ⟨t, ringOf code, count, first⟩) (hs : Sound t) (hc : CodeOk t.slots.val code)
    (hme : me < t.n.val) (hf : s.Fit t) (ht : s.trio = [] ∨ s.trio.length = (groupsOf t.n.val me).length)
    (h : deal t me code count first s = some y) :
    List.Forall₂ (fun (v : Vector) (x : Ring × Option Kind) => ∃ g, v = some (x.1, g) ∧ g.planes = coords x.1 ∧ g.count = count) y.1 (partsOf code) ∧
      y.2.1.length ≤ 2 ^ 22 * (count + 1) ∧ y.2.2.Fit t ∧ y.2.2.trio.length = s.trio.length := by
  unfold deal at h
  dsimp only at h
  split at h
  · exact Supply.onGroups_shape hp rfl hf (ht.resolve_left ‹_ ∧ _›.1) h
  · exact Supply.onPairs_shape hp rfl hf h

theorem choose_shape {t ρ me shape runs values s y} (ht : Valid t) (hf : s.Fit t) (h : choose t ρ me shape runs values s = some y) :
    y.1.planes = coords ρ ∧ y.1.count = values.count ∧ y.2.1.length ≤ 2 ^ 18 * (runs.getD me ([], 0)).2 ∧ y.2.2.Fit t ∧ y.2.2.trio = s.trio :=
  Slices.choose_shape ht hf h

theorem chosen_shape {t ρ j runs x l y} (h : chosen t ρ j runs x l = .ok y) : y.1.planes = x.planes ∧ y.1.count = x.count := Slices.chosen_shape h

theorem take_shape {M : Merging} {g j l y} (h : M.take g j l = .ok y) : y.1.planes = g.planes ∧ y.1.count = g.count := Supply.merge_take_shape h

theorem finish_shape {M : Merging} {g} (hp : M.p.Ok) (hg : g.count = M.columns * M.p.groups) :
    (M.finish g).count = M.p.count ∧ (M.finish g).planes = match M.κ with
      | .Zero true => M.p.t.slots.val * coords M.p.ρ
      | .Zero false => M.p.t.slots.val * lanes M.p.ρ
      | _ => M.p.t.n.val * coords M.p.ρ := Supply.merge_finish_shape hp hg

theorem hand_shape (t : Terms) (ρ : Ring) (κ : Kind) (count shift : ℕ) (x v : Option Grid) (ht : Valid t) :
    (hand t ρ κ count shift x v).2.planes = (unknowns t ρ κ []).length ∧ (hand t ρ κ count shift x v).2.count = count ∧
      ∀ j, ((hand t ρ κ count shift x v).1 j).length ≤ 2 ^ 10 * count := Slices.hand_shape t ρ κ count shift x v ht

theorem takeSlices_shape {t ρ me κ shift x l y} (h : takeSlices t ρ me κ shift x l = .ok y) : y.1.planes = x.planes ∧ y.1.count = x.count :=
  Slices.turns_shape (Slices.takeSlices_eq me shift x l ▸ h)

theorem unknowns_length (t : Terms) (ρ : Ring) (y : List (Pt ρ)) :
    (unknowns t ρ (.Wire .Lanes) y).length = t.slots.val * lanes ρ ∧ (unknowns t ρ (.Wire .OneLanes) y).length = lanes ρ ∧
    (unknowns t ρ (.Wire .Whole) y).length = t.slots.val * coords ρ ∧ (unknowns t ρ (.Wire .OneWhole) y).length = coords ρ ∧
    (unknowns t ρ (.Wire .Equal) y).length = 1 ∧ (unknowns t ρ (.Wire .OnePlain) y).length = 1 ∧
    (unknowns t ρ (.Wire .Plain) y).length = t.slots.val ∧ (unknowns t ρ (.Wire .Level) y).length = coords ρ ∧
    (unknowns t ρ .Gate y).length = coords ρ := by
  simp [unknowns, slotsOf, basis, Single, List.length_flatMap]

theorem dealtBy_ok {P : program.Plan} (hP : Formed P) {i : ℕ} (hi : i < P.nodes.val.length) (j : ℕ) :
    RunsOk (nodeAt P i).count.val (dealtBy P i j) := Places.dealtBy_ok hP hi j

theorem form_shape (ρ : Ring) (x : List Vector) (f : program.Form) (count : ℕ) :
    (form ρ x f count).planes = coords ρ ∧ (form ρ x f count).count = count := Places.form_shape ρ x f count

end Refine.LargeEngine.Proof
