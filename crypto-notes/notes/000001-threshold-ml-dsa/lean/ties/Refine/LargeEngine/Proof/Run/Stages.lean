import Refine.LargeEngine.Proof.Run.Facts
import Refine.LargeEngine.Proof.Run.Draft
/-! Results, stages and the roles of the check. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Build
variable {P : Plan} {r : ℕ}

theorem branchOk {α : Type} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result α Abort) = ok (.Continue v) := rfl
theorem branchErr {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) = ok (.Break (.Err e)) := rfl
theorem fromErr (α : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

/-- Each place stands in a class of its round. -/
theorem class_of {i : ℕ} (hi : i < P.steps.val.length) (hr : (stepAt P i).ring ≠ .Huge) :
    ∃ c ∈ classes P (stepAt P i).round.val, i ∈ c.steps := by
  simp only [classes, List.mem_flatMap, List.mem_range]
  have hk : kindNumber (stepAt P i) < 3 := by unfold kindNumber; split <;> omega
  have hm : (stepAt P i).ring ∈ [Ring.Bit, .Small, .Wide, .Q] := by revert hr; cases (stepAt P i).ring <;> simp
  have hl : i ∈ (List.range P.steps.val.length).filter fun j => decide ((stepAt P j).round.val = (stepAt P i).round.val ∧
      (stepAt P j).ring = (stepAt P i).ring ∧ kindNumber (stepAt P j) = kindNumber (stepAt P i)) := by simp [hi]
  by_cases e : kindNumber (stepAt P i) = 2
  · exact ⟨⟨_, _, [i], _⟩, ⟨_, hk, _, hm, by rw [if_pos e]; exact List.mem_map_of_mem hl⟩, by simp⟩
  · exact ⟨⟨_, _, _, _⟩, ⟨_, hk, _, hm, by rw [if_neg e, if_neg (List.ne_nil_of_mem hl)]; exact List.mem_singleton_self _⟩, hl⟩

/-! ## Stages -/
theorem levels_ok [W : Fact Words64] (h : Formed P) : 1 ≤ levels P ∧ levels P ≤ 20 := (((reading_holds W.out).1 P).2 h).2.2.2
theorem stage_deal : stage P r = .Deal ↔ r = 1 := by
  unfold stage; split_ifs <;> simp_all
  rcases rounds P - r with _ | _ | _ | _ | _ <;> simp
theorem stage_cases (P : Plan) (r : ℕ) : let L := P.last.val; let n := rounds P
    (r = 1 ∧ stage P r = .Deal) ∨ r ≠ 1 ∧ ((r ≤ L ∧ stage P r = .Places) ∨ (r = L + 1 ∧ stage P r = .Notes) ∨ L + 1 < r ∧
    ((r + 3 < n ∧ stage P r = .Level (word (r - L - 2))) ∨ (r + 3 = n ∧ stage P r = .Echo) ∨ (r + 2 = n ∧ stage P r = .Form) ∨
    (r + 1 = n ∧ stage P r = .Blind) ∨ (r = n ∧ stage P r = .Last) ∨ n < r ∧ stage P r = .Over)) := by
  unfold stage
  dsimp only
  split_ifs with a b c d e
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨a, .inl ⟨b, rfl⟩⟩
  · exact .inr ⟨a, .inr (.inl ⟨c, rfl⟩)⟩
  · exact .inr ⟨a, .inr (.inr ⟨by omega, .inl ⟨d, rfl⟩⟩)⟩
  · refine .inr ⟨a, .inr (.inr ⟨by omega, .inr ?_⟩)⟩
    have : rounds P - r = 3 ∨ rounds P - r = 2 ∨ rounds P - r = 1 ∨ rounds P - r = 0 := by omega
    rcases this with f | f | f | f <;> rw [f] <;> simp <;> omega
  · exact .inr ⟨a, .inr (.inr ⟨by omega, .inr (.inr (.inr (.inr (.inr ⟨by omega, rfl⟩))))⟩)⟩
theorem stage_over : stage P r = .Over ↔ rounds P < r := by
  have := stage_cases P r
  have : P.last.val + 5 ≤ rounds P := by unfold rounds; omega
  grind
theorem stage_last : stage P r = .Last ↔ r = rounds P := by
  have := stage_cases P r
  have : P.last.val + 5 ≤ rounds P := by unfold rounds; omega
  grind
theorem stage_blind : stage P r = .Blind ↔ r + 1 = rounds P := by
  have := stage_cases P r
  have : P.last.val + 5 ≤ rounds P := by unfold rounds; omega
  grind

/-! ## Points and roles -/
/-- After the last round of places all points stand. -/
theorem Party.Ready.stands {s : Party} (h : s.Ready) (hr : s.plan.last.val < s.round) : Stands s.plan s.points := by
  have := h.plan.1.last
  refine ⟨h.points.1, fun i hi => ((h.points.2 i hi).resolve_left fun c => c.2 ⟨?_, by omega⟩)⟩
  have := (h.plan.1.nodes i (h.points.1 ▸ hi)).2.1
  omega
theorem map_testAt {α : Type} (P : Plan) (f : Test → α) : (List.range P.tests.val.length).map (fun i => f (testAt P i)) = P.tests.val.map f :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [testAt, h]
theorem tests_le (h : Formed P) : P.tests.val.length ≤ 5 := by
  simpa using (congrArg List.length h.rings).le.trans (List.length_filter_le ..)
theorem rowsIn_rings (P : Plan) : (rowsIn P).map (·.1) = (P.tests.val.filter (·.rows.isSome)).map (·.ring) := by
  unfold rowsIn
  induction P.tests.val with
  | nil => rfl
  | cons T l ih => cases e : T.rows <;> simp_all
/-- The roles of the check follow the tests with rows. -/
theorem Proves.rings {me l : ℕ} {x : check.Prover} {c : Proving} {sent : Prop} (h : Proves P me x c l sent) :
    c.map (·.ring) = (rowsIn P).map (·.1) := by
  have e : c.map (·.ring) = (c.map (·.test)).map fun i => (testAt P i).ring := by
    rw [List.map_map]; exact List.map_congr_left h.tests.2
  have e' := congrArg (fun l => (l.filter fun T : Test => T.rows.isSome).map (·.ring)) (map_testAt P id)
  simp only [List.map_id, List.filter_map, List.map_map] at e'
  rw [e, h.tests.1, rowsIn_rings, ← e']; rfl
theorem rowsIn_ok (h : Formed P) {x : Ring × program.Rows} (hx : x ∈ rowsIn P) : ∃ T ∈ P.tests.val, T.ring = x.1 ∧ T.rows = some x.2 ∧
    x.1 ≠ .Huge ∧ nats x.2.blocks.val = (layout P.steps.val x.1).blocks := by
  obtain ⟨T, hT, e⟩ := List.mem_filterMap.1 hx
  obtain ⟨R, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have := (h.tests T hT).2
  rw [e'] at this
  exact ⟨T, hT, rfl, e', this.1, this.2.2.1⟩

end Refine.LargeEngine
