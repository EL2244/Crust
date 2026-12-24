import Refine.LargeEngine.Proof.Program.Kit
/-! # What the parts of calls change, and the mass -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} {P : Plan}

/-! ## Bounds from the mass -/
theorem le_sum {α : Type} {l : List α} (f : α → ℕ) {x : α} (h : x ∈ l) : f x ≤ (l.map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
theorem len_le_sum {α : Type} (l : List α) (f : α → ℕ) (h : ∀ x, 1 ≤ f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => have := h x; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
theorem nodes_le (P : Plan) : P.nodes.val.length ≤ mass P := by
  have := len_le_sum P.nodes.val (fun n => n.count.val + named n.op + 1) fun _ => by omega
  unfold mass; omega
theorem pools_le (P : Plan) : P.pools.val.length ≤ mass P := by
  have := len_le_sum P.pools.val (fun x => x.2.val + 1) fun _ => by omega
  unfold mass; omega
theorem steps_le (P : Plan) : P.steps.val.length ≤ mass P := by
  have := len_le_sum P.steps.val (fun s => (s.form.products.val.length + 2) * (s.count.val + 1) + starred s.form s.count.val)
    fun _ => Nat.le_add_right_of_le (Nat.mul_pos (by omega) (by omega))
  unfold mass; omega
theorem last_le (P : Plan) : P.last.val ≤ mass P := by unfold mass; omega
theorem nodeAt_lt {w : ℕ} (h : w < P.nodes.val.length) : nodeAt P w = P.nodes.val[w] := by simp [nodeAt, h]
theorem nodeAt_ge {w : ℕ} (h : P.nodes.val.length ≤ w) : nodeAt P w = ⟨.Bit, 1#usize, .Lanes, .Given, 0#usize⟩ := by simp [nodeAt, h]
theorem nodeAt_mem {w : ℕ} (h : w < P.nodes.val.length) : nodeAt P w ∈ P.nodes.val := by rw [nodeAt_lt h]; exact List.getElem_mem _
theorem stepAt_lt {w : ℕ} (h : w < P.steps.val.length) : stepAt P w = P.steps.val[w] := by simp [stepAt, h]
theorem poolAt_lt {w : ℕ} (h : w < P.pools.val.length) : poolAt P w = P.pools.val[w] := by simp [poolAt, h]
theorem poolAt_ge {w : ℕ} (h : P.pools.val.length ≤ w) : poolAt P w = (.Gate .Bit, 0#usize) := by simp [poolAt, h]
theorem count_le (P : Plan) (w : ℕ) : (nodeAt P w).count.val ≤ mass P + 1 := by
  by_cases h : w < P.nodes.val.length
  · have := le_sum (fun n : Node => n.count.val + named n.op + 1) (nodeAt_mem h)
    unfold mass; omega
  · rw [nodeAt_ge (by omega)]; simp
theorem pool_le (P : Plan) (k : ℕ) : (poolAt P k).2.val ≤ mass P := by
  by_cases h : k < P.pools.val.length
  · have := le_sum (fun x : Code × Usize => x.2.val + 1) (List.getElem_mem h)
    rw [poolAt_lt h]; unfold mass; omega
  · rw [poolAt_ge (by omega)]; simp

/-- What holds of a program, refused or not. -/
structure Sane (P : Plan) : Prop where
  terms : P.terms.slots.val ≤ 256
  tests : P.tests.val = []
  last : 2 ≤ P.last.val
  ready : ∀ n ∈ P.nodes.val, n.ready.val ≤ P.last.val
theorem ready_le (h : ∀ n ∈ P.nodes.val, n.ready.val ≤ P.last.val) (w : ℕ) : (nodeAt P w).ready.val ≤ P.last.val := by
  by_cases hw : w < P.nodes.val.length
  · exact h _ (nodeAt_mem hw)
  · rw [nodeAt_ge (by omega)]; simp
theorem readyOf_le (h : ∀ n ∈ P.nodes.val, n.ready.val ≤ P.last.val) (l : List Wire) : readyOf P l ≤ P.last.val :=
  most_le fun x hx => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact ready_le h _
theorem formRound_le (h : Sane P) (f : Form) : formRound P f ≤ P.last.val + 1 := by
  have := readyOf_le h.ready (formWires f); have := h.last; unfold formRound; omega
theorem formCount_le (P : Plan) (f : Form) : formCount P f ≤ mass P + 1 := by
  unfold formCount
  cases f.star with
  | none => exact count_le ..
  | some x => exact (Nat.div_le_self ..).trans (count_le ..)

/-! ## The three parts on plans -/
/-- A plan with one more vector, with more words in a pool, or with one more place. -/
def withNode (P : Plan) (n : Node) : Plan := { P with nodes := snoc P.nodes n }
def poolOf (P : Plan) (code : Code) : ℕ := P.pools.val.findIdx (·.1 = code)
def wordsOf (P : Plan) (code : Code) : Words := ⟨word (poolOf P code), word (poolAt P (poolOf P code)).2.val⟩
def morePools (P : Plan) (code : Code) (k : ℕ) : List (Code × Usize) :=
  if poolOf P code < P.pools.val.length then P.pools.val.set (poolOf P code) (code, word ((poolAt P (poolOf P code)).2.val + k))
  else P.pools.val ++ [(code, word k)]
def withWords (P : Plan) (code : Code) (k : ℕ) : Plan := { P with pools := vec (morePools P code k) }
def withStep (P : Plan) (s : Step) (round : ℕ) : Plan := { P with last := word (max P.last.val round), steps := snoc P.steps s }
theorem addNode_run (ρ k s op r) (c : Program) : addNode ρ k s op r c =
    (word c.plan.nodes.val.length, ruled { c with plan := withNode c.plan ⟨ρ, word k, s, op, word r⟩ } (0 < k)) := by
  simp only [addNode, ruled, rule, withNode]; congr
theorem takeWords_run (code k) (c : Program) : takeWords code k c = (wordsOf c.plan code, { c with plan := withWords c.plan code k }) := rfl
theorem addStep_run (r kind ρ k f out) (c : Program) :
    addStep r kind ρ k f out c = ((), { c with plan := withStep c.plan ⟨word r, kind, ρ, word k, f, out⟩ r }) := rfl
theorem rule_run (p : Prop) (c : Program) : rule p c = ((), ruled c p) := rfl
theorem plan_run (c : Program) : plan c = (c.plan, c) := rfl
section
variable (n : Node) (code : Code) (k r : ℕ) (s : Step)
@[simp] theorem withNode_terms : (withNode P n).terms = P.terms := rfl
@[simp] theorem withNode_steps : (withNode P n).steps = P.steps := rfl
@[simp] theorem withNode_pools : (withNode P n).pools = P.pools := rfl
@[simp] theorem withNode_last : (withNode P n).last = P.last := rfl
@[simp] theorem withNode_tests : (withNode P n).tests = P.tests := rfl
@[simp] theorem withNode_groups : (withNode P n).groups = P.groups := rfl
@[simp] theorem withNode_values : (withNode P n).values = P.values := rfl
@[simp] theorem withWords_terms : (withWords P code k).terms = P.terms := rfl
@[simp] theorem withWords_nodes : (withWords P code k).nodes = P.nodes := rfl
@[simp] theorem withWords_steps : (withWords P code k).steps = P.steps := rfl
@[simp] theorem withWords_last : (withWords P code k).last = P.last := rfl
@[simp] theorem withWords_tests : (withWords P code k).tests = P.tests := rfl
@[simp] theorem withWords_groups : (withWords P code k).groups = P.groups := rfl
@[simp] theorem withWords_values : (withWords P code k).values = P.values := rfl
@[simp] theorem withStep_terms : (withStep P s r).terms = P.terms := rfl
@[simp] theorem withStep_nodes : (withStep P s r).nodes = P.nodes := rfl
@[simp] theorem withStep_pools : (withStep P s r).pools = P.pools := rfl
@[simp] theorem withStep_tests : (withStep P s r).tests = P.tests := rfl
@[simp] theorem withStep_groups : (withStep P s r).groups = P.groups := rfl
@[simp] theorem withStep_values : (withStep P s r).values = P.values := rfl
@[simp] theorem withWords_nodeAt (w : ℕ) : nodeAt (withWords P code k) w = nodeAt P w := rfl
@[simp] theorem withStep_nodeAt (w : ℕ) : nodeAt (withStep P s r) w = nodeAt P w := rfl
@[simp] theorem withNode_stepAt (w : ℕ) : stepAt (withNode P n) w = stepAt P w := rfl
@[simp] theorem withWords_stepAt (w : ℕ) : stepAt (withWords P code k) w = stepAt P w := rfl
@[simp] theorem withNode_poolAt (w : ℕ) : poolAt (withNode P n) w = poolAt P w := rfl
@[simp] theorem withStep_poolAt (w : ℕ) : poolAt (withStep P s r) w = poolAt P w := rfl
theorem poolOf_le : poolOf P code ≤ P.pools.val.length := List.findIdx_le_length
theorem poolOf_code (h : poolOf P code < P.pools.val.length) : (poolAt P (poolOf P code)).1 = code := by
  have := List.findIdx_getElem (w := h)
  rw [poolAt_lt h]; exact of_decide_eq_true this
theorem poolOf_new (h : ¬ poolOf P code < P.pools.val.length) : ∀ x ∈ P.pools.val, x.1 ≠ code := by
  have := List.findIdx_eq_length.1 (le_antisymm (poolOf_le code) (not_lt.1 h))
  simpa using this
theorem morePools_length : (morePools P code k).length = max P.pools.val.length (poolOf P code + 1) := by
  have := poolOf_le (P := P) code
  unfold morePools; split <;> simp <;> omega

variable [W : Fact Words64] (h : mass P < 2 ^ 60)
include h
theorem withNode_nodes : (withNode P n).nodes.val = P.nodes.val ++ [n] := snoc_val _ (by have := nodes_le P; omega)
theorem withStep_steps : (withStep P s r).steps.val = P.steps.val ++ [s] := snoc_val _ (by have := steps_le P; omega)
theorem withWords_pools : (withWords P code k).pools.val = morePools P code k :=
  vec_val (by have := pools_le P; have := poolOf_le (P := P) code; rw [morePools_length]; omega)
theorem withStep_last (hr : r < 2 ^ 61) : (withStep P s r).last.val = max P.last.val r :=
  word_val (by have := last_le P; omega)
theorem withNode_old {w : ℕ} (hw : w < P.nodes.val.length) : nodeAt (withNode P n) w = nodeAt P w := by
  simp [nodeAt, withNode_nodes n h, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]
theorem withNode_new : nodeAt (withNode P n) P.nodes.val.length = n := by
  simp [nodeAt, withNode_nodes n h, List.getD_eq_getElem?_getD]
theorem withStep_old {w : ℕ} (hw : w < P.steps.val.length) : stepAt (withStep P s r) w = stepAt P w := by
  simp [stepAt, withStep_steps r s h, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]
theorem withStep_new : stepAt (withStep P s r) P.steps.val.length = s := by
  simp [stepAt, withStep_steps r s h, List.getD_eq_getElem?_getD]
theorem withWords_poolAt (j : ℕ) : poolAt (withWords P code k) j =
    if j = poolOf P code then (code, word ((poolAt P j).2.val + k)) else poolAt P j := by
  have hl := poolOf_le (P := P) code
  simp only [poolAt, withWords_pools code k h, morePools, List.getD_eq_getElem?_getD]
  by_cases c : poolOf P code < P.pools.val.length
  · rw [if_pos c]
    split_ifs with e
    · subst e; simp [c]
    · rw [List.getElem?_set_ne (Ne.symm e)]
  · rw [if_neg c]
    have e0 : poolOf P code = P.pools.val.length := by omega
    split_ifs with e
    · subst e; simp [e0]
    · by_cases c' : j < P.pools.val.length
      · rw [List.getElem?_append_left c']
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem mass_withNode : mass (withNode P n) = mass P + (n.count.val + named n.op + 1) := by
  simp only [mass, withNode_nodes n h, withNode_pools, withNode_steps, withNode_last, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  omega
theorem mass_withStep (hr : r ≤ P.last.val + 1) :
    mass (withStep P s r) ≤ mass P + ((s.form.products.val.length + 2) * (s.count.val + 1) + starred s.form s.count.val) + 1 := by
  have := last_le P
  simp only [mass, withStep_steps r s h, withStep_pools, withStep_nodes, withStep_last r s h (by omega), List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega
theorem mass_withWords (hk : k < 2 ^ 60) : mass (withWords P code k) ≤ mass P + (k + 1) := by
  have hp := pool_le P (poolOf P code)
  have key : ((morePools P code k).map fun x => x.2.val + 1).sum ≤ (P.pools.val.map fun x => x.2.val + 1).sum + (k + 1) := by
    unfold morePools
    split
    · rename_i c
      rw [List.map_set, List.sum_set, poolAt_lt c] at *
      have e := List.sum_take_add_sum_drop (P.pools.val.map fun x => x.2.val + 1) (poolOf P code)
      rw [List.drop_eq_getElem_cons (by simpa using c), List.sum_cons] at e
      simp only [List.length_map, c, if_true, List.getElem_map] at e ⊢
      rw [word_val (by omega)]; omega
    · simp [word_val (show k < 2 ^ 64 by omega)]
  simp only [mass, withWords_pools code k h, withWords_nodes, withWords_steps, withWords_last]
  omega
end

end Refine.LargeEngine.Build
