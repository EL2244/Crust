import Refine.LargeEngine.Witness.Plan
/-! # Finished plans with a lift, with a place by values on residues and with a place into the widest ring -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open Build
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [W : Fact Words64] {t : points.Terms}
/-- A program that is not refused and has a place gives a finished plan with its places and vectors. -/
theorem finished {c : Program} {n : ℕ} (h : Built c n) (good : c.refused = false) {s : Step} (hs : s ∈ c.plan.steps.val) :
    ∃ P, Formed P ∧ P.terms = c.plan.terms ∧ s ∈ P.steps.val := by
  obtain ⟨P, hP⟩ : ∃ P, P ∈ finish c := ⟨_, by rw [finish, if_pos ⟨good, List.ne_nil_of_mem hs⟩, Option.mem_def]⟩
  obtain ⟨f, ⟨e, -⟩, e', -⟩ := ((closes_holds W.out).2 _ _ h).2 P hP
  exact ⟨P, f, e, by rw [e']; exact hs⟩
/-- The form that reads one vector. -/
def one (w : Wire) : Form := ⟨.new _, some w, none⟩
theorem lift_plan (v : Valid t) : ∃ P, Formed P ∧ P.terms = t ∧ ∃ s ∈ P.steps.val, IsLift s := by
  have good : ((Call.lift .Small 17#usize none 1).next (new t)).refused = false := by
    simp [Call.next, Build.lift, Build.sum, new, bind_run, map_run, plan_run, pure_run, Build.plan, rule, addNode, takeWords, addStep, snoc, vec_val,
      v, bitsOf, Build.firstOf, nodeAt, Has, countAt, Factor, Laned', word_small, poolAt]
  obtain ⟨e, s, hs, l⟩ : ((Call.lift .Small 17#usize none 1).next (new t)).plan.terms = t ∧
      ∃ s ∈ ((Call.lift .Small 17#usize none 1).next (new t)).plan.steps.val, IsLift s := by
    simp [Call.next, Build.lift, Build.sum, new, bind_run, map_run, plan_run, pure_run, Build.plan, rule, addNode, takeWords, addStep, snoc, vec_val,
      IsLift]
  obtain ⟨P, a, b, c⟩ := finished (.call _ (.new t 2 v le_rfl (by norm_num)) (m := 100) (by simp [Call.cost, noForm, starSize]) (by norm_num)) good hs
  exact ⟨P, a, b.trans e, s, c, l⟩
/-- The product of a lift modulo 2^9 in 17 digits, under the weight 2^8. -/
theorem weighed_met (V : Valid t) :
    ((Build.lift .Small 9#usize none 1 >>= (Build.weighed · 256#u64) >>= fun y => Build.keep ⟨vec [y], none, none⟩) (Build.new t)).2.refused = false := by
  have w (x : Usize) : word x.val = x := word_of_val x
  have w3 := w 3#usize; have w4 := w 4#usize; have w5 := w 5#usize; have w8 := w 8#usize
  simp only [UScalar.ofNatCore_val_eq] at w3 w4 w5 w8
  obtain ⟨y, d, e, rfl, r, ts, a, l, l', en⟩ : ∃ y d, (Build.lift .Small 9#usize none 1 >>= (Build.weighed · 256#u64)) (Build.new t) = (y, d) ∧
      y = (2#usize, 5#usize) ∧ d.refused = false ∧ d.plan.tests.val = [] ∧ ∃ a l l', d.plan.nodes.val = [⟨.Small, 1#usize, .Lanes, .Drawn a, 1#usize⟩,
        ⟨.Small, 1#usize, .Lanes, .Root 0#usize, 2#usize⟩, ⟨.Small, 1#usize, .Lanes, .Iota 0#usize, 2#usize⟩, ⟨.Small, 1#usize, .Lanes, .Sum l 0#u64, 2#usize⟩,
        ⟨.Bit, 1#usize, .Lanes, .Parity 3#usize, 2#usize⟩, ⟨.Small, 1#usize, .Lanes, .Sum l' 0#u64, 2#usize⟩] := by
    simp only [Build.lift, bind_run, plan_run, show (Build.new t).plan.values = false from rfl, Bool.false_eq_true, if_false]
    simp [new, map_run, pure_run, rule, addNode, takeWords, addStep, snoc, vec_val, V, bitsOf, word_small, poolAt, w3, w4, w8]
    simp [Build.weighed, Build.sum, bind_run, map_run, plan_run, rule, addNode, snoc, vec_val, Build.firstOf, nodeAt, Has, countAt, Factor,
      Laned', word_small, Open, supplyOf, IsRoot, readyOf, most, w5]
    exact ⟨_, rfl, rfl, rfl, _, _, _, vec_val (by simp)⟩
  have : Build.Reads d.plan ⟨vec [(2#usize, 5#usize)], none, none⟩ False := by
    refine ⟨by simp [formWires, vec_val, Open, supplyOf, IsRoot, nodeAt, en, ts], ?_⟩
    constructor <;> simp [formWires, vec_val, formRound, readyOf, most, nodeAt, Has, countAt, Build.formRing, formCount, Build.firstOf, en]
  have fc : formCount d.plan ⟨vec [(2#usize, 5#usize)], none, none⟩ = 1 := by simp [formCount, formWires, vec_val, Build.firstOf, nodeAt, en]
  rw [bind_run, e]
  simp [Build.keep, bind_run, map_run, Build.plan, rule, addNode, takeWords, addStep, r, fc, this]
theorem given_eq (v : Valid t) {ρ : Ring} (h : ρ ≠ .Huge) : (Call.given ρ .Lanes 1).next (new t) =
    ⟨⟨t, vec [⟨ρ, 1#usize, .Lanes, .Given, 0#usize⟩], .new _, .new _, 2#usize, .new _, false, false⟩, false⟩ := by
  simp [Call.next, given, new, bind_run, plan_run, rule, addNode, snoc, vec_val, v, Admits, h]
theorem reads_one (v : Valid t) {ρ : Ring} (h : ρ ≠ .Huge) : Build.Reads ((Call.given ρ .Lanes 1).next (new t)).plan (one 0#usize) False := by
  refine ⟨by simp [given_eq v h, one, formWires, vec_val, Open, supplyOf, IsRoot, nodeAt], ?_⟩
  constructor <;> simp [given_eq v h, one, formWires, vec_val, formRound, readyOf, most, nodeAt, Has, countAt, Build.formRing, formCount, Build.firstOf]
/-- A place by values with the target a on one given vector of the ring. -/
theorem values_plan (v : Valid t) {ρ : Ring} {a : To} (h : ρ = .Q ∧ a = .Equal ∨ ρ = .Wide ∧ a = .Coordinates 1#usize) :
    ∃ P, Formed P ∧ P.terms = t ∧ ∃ s ∈ P.steps.val, s.ring = ρ ∧ ∃ w, s.kind = .Values a w := by
  have hρ : ρ ≠ .Huge := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have r := reads_one v hρ
  have s : 0 < t.slots.val := v.slots.1
  have small := v.small
  have d : ∀ (x : Makes Wire) c, (discard x : Makes Unit) c = ((), (x c).2) := fun _ _ => rfl
  have built : Built ((Call.keepValues (one 0#usize) a).next ((Call.given ρ .Lanes 1).next (new t))) 2000 :=
    .call _ (.call _ (.new t 2 v le_rfl (by norm_num)) (m := 4) (by simp [Call.cost]) (by norm_num)) (by
      rw [given_eq v hρ]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Call.cost, placed, gives, lanes, formCount, Build.formRing, Build.firstOf, formWires, one, nodeAt, vec_val, starSize] <;> omega) (by norm_num)
  obtain ⟨good, e, s, hs, l⟩ : let c := (Call.keepValues (one 0#usize) a).next ((Call.given ρ .Lanes 1).next (new t))
      c.refused = false ∧ c.plan.terms = t ∧ ∃ s ∈ c.plan.steps.val, s.ring = ρ ∧ ∃ w, s.kind = .Values a w := by
    rw [given_eq v hρ] at r ⊢
    dsimp only [one] at r
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Call.next, keepValues, placed, r, bind_run, map_run, plan_run, pure_run, Build.plan, rule, addNode, takeWords, addStep, Takes, gives,
        Widens, lanes, Build.formRing, formCount, Build.firstOf, formWires, one, nodeAt, vec_val, s, wider, heldIn, Build.cast, Open, supplyOf, IsRoot, snoc,
        word_small, d]
  obtain ⟨P, a, b, c⟩ := finished built good hs
  exact ⟨P, a, b.trans e, s, c, l⟩

end Refine.LargeEngine.Reached
