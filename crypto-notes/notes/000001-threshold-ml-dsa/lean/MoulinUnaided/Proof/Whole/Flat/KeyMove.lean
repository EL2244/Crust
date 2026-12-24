import MoulinUnaided.Proof.Whole.Flat.KeyBookAims
import MoulinUnaided.Proof.Whole.Flat.KeyUpAdd
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads Wider)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern patterns chosen crowd)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
variable {G : Setup} {l : Places} {x x' : Lanes}

theorem lane_congr {ρ ρ' : ℕ} (e : G.on ρ = G.on ρ') : lane G ρ = lane G ρ' :=
  congrArg (fun S : Finset (Party G) => (some ((lead S).elim 0 fun h => .ofNat 128 (G.point h - 1),
    (S ∩ G.C).image (SeedLayer.place (G := eng G) false)) : Lane)) e
theorem Marked.born {gs : Gates G} {z : State G} (h : Marked gs x z) {g} (hg : g ∈ gs) :
    ∃ y ∈ gs, ∃ ρ, y.task.kind = .make ρ ∧ lineOf z g.key = lane G ρ := by
  have lt : g.key < (z.runs.filterMap Kinds.born).length := gens_length h.runs ▸ (h.below g hg).1
  rw [lineOf_eq, List.getElem?_eq_getElem lt]
  obtain ⟨u, hu, b⟩ := List.mem_filterMap.1 (List.getElem_mem lt)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have lt' : i < gs.length := h.runs.length_eq ▸ hi
  have ran : Ran gs gs[i] z.runs[i] := List.forall₂_iff_get.1 h.runs |>.2 i lt' hi
  have mem := List.getElem_mem lt'
  generalize (z.runs.filterMap Kinds.born)[g.key] = ρ at b
  generalize z.runs[i] = u at b ran
  generalize gs[i] = y at ran mem
  cases u <;> cases b
  obtain ⟨s, ⟨ρ' | _ | _⟩, _, _⟩ := y
  · exact ⟨_, mem, ρ', rfl, lane_congr ran.2.1⟩
  all_goals exact absurd ran.2.2 nofun
variable (sub : ∀ c, x.2 c → x'.2 c) (same : ∀ c, x.2 c → (c = x.1 ↔ c = x'.1))
include same in
theorem aim_same {m : Marks G} {t} (h : Admitted l x m t) : aim m x' t = aim m x t := by
  obtain ⟨ρ | _ | _⟩ := t
  · simp only [aim, same _ (h.2 ρ rfl).2]
  all_goals rfl
include sub same
theorem aims_same {m : Marks G} {u v y} (h : (aims l x m u v y).isSome) : aims l x' m u v y = aims l x m u v y := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := aims_iff.1 ha
  rw [ha]
  exact aims_iff.2 ⟨⟨⟨h1.1, fun ρ e => ⟨(h1.2 ρ e).1, sub _ (h1.2 ρ e).2⟩⟩, h2⟩, by rw [aim_same same h1]⟩
theorem Rel.move (W : Wider) {z : St G} {w} (h : Rel l x z w) : Rel l x' z w := by
  have wide (y) (hy : (aimsAt l x z w y).isSome) : aimsAt l x' z w y = aimsAt l x z w y := aims_same sub same hy
  have hon (s y) (hy : (aimsAt l x z w y).isSome) : (aimsAt l x' z w).on s y = (aimsAt l x z w).on s y := by
    unfold Moulin.Engine.Maj.Sides.Aim.on
    rw [wide y hy]
  have M := h.later.1.1
  refine ⟨⟨⟨{ M with line := fun g hg => ?_ }, h.later.1.2⟩, h.later.2⟩,
    (W _ (Lower G) (rules G 0) _ _ _ (lay_renum 0) renames h.world).1 _ wide, ?_, h.leads, fun y hy => ?_, h.gates,
    fun y hy ρ e => ⟨(h.early y hy ρ e).1, sub _ (h.early y hy ρ e).2⟩, fun s => ?_⟩
  · obtain ⟨y, hy, ρ, e, q⟩ := M.born hg
    rw [M.line g hg, q, decide_eq_decide]
    exact same _ (h.early y hy ρ e).2
  · refine h.runs.trans (List.map_congr_left fun y hy => ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.world.runs b hb)
    rw [aim_same same (aims_iff.1 ha).1.1]
  · rw [wide _ (h.sent y hy)]; exact h.sent y hy
  · have b := h.book s
    exact ⟨b.count, b.leads, b.sent.trans (List.filterMap_congr fun y hy => by rw [hon s _ (h.sent y hy)]), b.gates,
      fun i hi => b.runs i fun y hy => hon s _ (h.world.runs y (List.mem_of_getElem? hy)) ▸ hi y hy⟩
end MoulinUnaided.Whole.Marking.Spot.Kinds
