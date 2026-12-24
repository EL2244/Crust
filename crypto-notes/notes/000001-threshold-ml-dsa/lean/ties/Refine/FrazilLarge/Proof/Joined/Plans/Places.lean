import Refine.FrazilLarge.Proof.Joined.Plans.Calls
/-! # Places: gates, values and lifts -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
open Refine.LargeEngine.Build (bind_run plan_run rule_run pure_run takeWords_run addNode_run addStep_run ruled_true starSize placed)
variable {c : Program} {P : Plan} {j u k : ℕ} {ρ : Ring} {s : Shape} {w : Wire} {equal : Prop}

/-- A form may read w. -/
def Able (P : Plan) (equal : Prop) (ρ : Ring) (k : ℕ) (w : Wire) : Prop := ∃ s, (s = .Equal ∨ s = .Lanes ∧ ¬ equal) ∧ Has P w ρ k s
theorem able_lanes (h : Has P w ρ k .Lanes) (e : ¬ equal := by simp) : Able P equal ρ k w := ⟨_, .inr ⟨rfl, e⟩, h⟩
theorem able_equal (h : Has P w ρ k .Equal) : Able P equal ρ k w := ⟨_, .inl rfl, h⟩
theorem fine_form {v : alloc.vec.Vec (Wire × Wire)} {x : Option Wire} (h0 : v.val ≠ [] ∨ x.isSome)
    (hv : ∀ a ∈ v.val, Able P equal ρ k a.1 ∧ Able P equal ρ k a.2) (hx : ∀ a ∈ x, Able P equal ρ k a) : Fine P ⟨v, x, none⟩ ρ k equal := by
  refine fine_plain rfl ?_ fun w hw => ?_
  · rcases h0 with h0 | h0
    · obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil h0; simp [formWires, e]
    · obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h0; simp [formWires]
  · simp only [formWires, Option.toList_none, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap, Option.mem_toList] at hw
    rcases hw with ⟨a, ha, hw⟩ | hw
    · rcases List.mem_pair.1 hw with rfl | rfl
      exacts [(hv a ha).1, (hv a ha).2]
    · exact hx w hw
theorem fine_linear (h : Able P equal ρ k w) : Fine P (Script.linear w) ρ k equal := fine_form (.inr rfl) (by simp) (by simpa)
theorem Fine.go {d : Program} {f} (g : Go c d) (star : f.star = none) (h : Fine c.plan f ρ k equal) : Fine d.plan f ρ k equal := by
  obtain ⟨rfl, rfl, h⟩ := h
  refine fine_plain star h.2.some fun w hw => ?_
  obtain ⟨-, s, a, b⟩ := h.2.wires w hw
  exact ⟨s, a, g.has ⟨h.1 w hw, (h.2.plain star w hw ▸ b).2⟩⟩

variable [W : Fact Words64]
theorem fine_products {l : List (Wire × Wire)} (h0 : l ≠ []) (hl : l.length < 2 ^ 64) (hv : ∀ a ∈ l, Able P equal ρ k a.1 ∧ Able P equal ρ k a.2) :
    Fine P (Script.products l) ρ k equal := fine_form (.inl (by rwa [vec_val hl])) (by rwa [vec_val hl]) (by simp)
theorem steps_new (h : mass P < 2 ^ 40) {Q : Plan} (e : Q.steps = P.steps) (st r) : (withStep Q st r).steps.val ≠ [] := by
  have := Build.steps_le P
  rw [show (withStep Q st r).steps.val = _ from Build.snoc_val (v := Q.steps) st (by rw [e]; omega)]; simp
variable (h : St c j) (hj : j + u < 262144)
include h hj
theorem keep {l : List (Wire × Wire)} {x : Option Wire} (h0 : l ≠ [] ∨ x.isSome) (hl : ∀ a ∈ l, Able c.plan False ρ k a.1 ∧ Able c.plan False ρ k a.2)
    (hx : ∀ a ∈ x, Able c.plan False ρ k a) (k0 : 0 < k) (hc : (l.length + 4) * (k + 1) + 1 ≤ 65536 * u) :
    Does (Script.keep l x) c (j + u) fun d w => Has d.plan w ρ k .Lanes ∧ d.plan.steps.val ≠ [] := by
  have v : (vector l).val = l := vector_val (by nlinarith)
  obtain ⟨e1, e2, e3⟩ := fine_form (v := vector l) (x := x) (v.symm ▸ h0) (v.symm ▸ hl) hx
  obtain ⟨m, n, -⟩ := h.facts
  obtain ⟨code, i, r, st, r', e⟩ : ∃ code i r st r', Build.keep ⟨vector l, x, none⟩ c = (word c.plan.nodes.val.length,
      { c with plan := withStep (withNode (withWords c.plan code k) ⟨ρ, word k, .Lanes, .Kept i, r⟩) st r' }) := by
    simp only [Build.keep, bind_run, plan_run, rule_run, pure_run, takeWords_run, addNode_run, addStep_run, e1, e2, ruled_true _ k0,
      ruled_true c (And.intro e3 trivial)]
    exact ⟨_, _, _, _, _, rfl⟩
  refine h.call (a := (Build.keep _ c).1) (.keep ⟨vector l, x, none⟩) (by simp only [Call.cost, e2, v]; exact hc) hj
    (((Build.calls_holds W.out).2 c).2.2.2.2.2.2.2.2.1 _) (d := (Build.keep _ c).2) rfl ?_ ?_ <;> rw [e]
  exacts [h.1, ⟨has_new (P := withWords c.plan code k) (n.trans (by norm_num)) h.tests (by nlinarith), steps_new (P := c.plan) (Q := withNode (withWords c.plan code k) _) (by omega) rfl st r'⟩]
theorem values {f t r n} {good : Prop} (hp : placed c.plan f t = ((ρ, k, r), good)) (hg : good) (ht : Takes t ρ k)
    (hy : gives t c.plan.terms.slots.val ρ k = (s, n)) (n0 : 0 < n)
    (hc : (f.products.val.length + 2) * (k + 1) + 3 * (n + 1) + starSize f k + 1 ≤ 65536 * u) :
    Does (Script.byValues f t) c (j + u) fun d w => Has d.plan w (heldIn t ρ) n s ∧ d.plan.steps.val ≠ [] := by
  obtain ⟨m, nl, -⟩ := h.facts
  obtain ⟨x, hx⟩ : ∃ x : Program, x = ⟨withNode (withWords c.plan (.Source (heldIn t ρ) s) n)
    ⟨heldIn t ρ, word n, s, .Kept (word c.plan.steps.val.length), word r⟩, c.refused⟩ := ⟨_, rfl⟩
  have a : Has x.plan (word c.plan.nodes.val.length) (heldIn t ρ) n s := hx ▸ has_new (P := withWords c.plan _ n) (nl.trans (by norm_num)) h.tests (by omega)
  have xl : x.plan.nodes.val.length < 2 ^ 40 := by rw [hx, nodes_new (P := withWords c.plan _ n) (nl.trans (by norm_num))]; simp; omega
  obtain ⟨z, st, z1, z2, z3, e⟩ : ∃ (z : Program) (st : _), z.refused = false ∧ Has z.plan (word c.plan.nodes.val.length) (heldIn t ρ) n s ∧
      z.plan.steps = c.plan.steps ∧ Build.keepValues f t c = (word c.plan.nodes.val.length, { z with plan := withStep z.plan st r }) := by
    simp only [Build.keepValues, bind_run, plan_run, rule_run, pure_run, takeWords_run, addNode_run, addStep_run, hp, hy, ruled_true _ n0,
      ruled_true c (And.intro hg ht), Build.withWords_nodes, ← hx]
    split
    · rename_i wd
      have e1 : heldIn t ρ = .Wide ∨ heldIn t ρ = .Huge := by
        rw [heldIn, if_pos wd]
        have : (wider ρ).isSome := by rcases wd with ⟨p, rfl⟩ | rfl <;> exact ht.1
        cases ρ <;> simp [wider] at this ⊢
      have e2 : s = .Whole ∨ s = .Level := by rcases wd with ⟨p, rfl⟩ | rfl <;> cases hy <;> simp
      have e : Build.cast (word c.plan.nodes.val.length) x = _ :=
        node_run ⟨a.1, a.2.1.symm ▸ e1, a.2.2.2.symm ▸ e2⟩ (a.2.2.1.symm ▸ n0 : 0 < countAt _ _) _ _
      refine ⟨(Build.cast (word c.plan.nodes.val.length) x).2, _, ?_, ?_, ?_, rfl⟩ <;> rw [e]
      exacts [hx ▸ h.1, has_old xl (hx ▸ h.tests) nofun a, hx ▸ rfl]
    · exact ⟨x, _, hx ▸ h.1, a, hx ▸ rfl, rfl⟩
  refine h.call (a := (Build.keepValues f t c).1) (.keepValues f t) (by simp only [Call.cost, hp, hy]; exact hc) hj
    (((Build.calls_holds W.out).2 c).2.2.2.2.2.2.2.2.2.1 f t) (d := (Build.keepValues f t c).2) rfl ?_ ?_ <;> rw [e]
  exacts [z1, ⟨z2, steps_new (P := c.plan) (by omega) z3 st r⟩]
/-- A place by values on a form, and on one single wire. -/
theorem byValues {f t n} (hf : Fine c.plan f ρ k (∃ s, t = .Same s)) (h1 : ¬ (t = .Load ∨ t = .Level)) (ht : Takes t ρ k)
    (hy : gives t c.plan.terms.slots.val ρ k = (s, n)) (n0 : 0 < n)
    (hc : (f.products.val.length + 2) * (k + 1) + 3 * (n + 1) + starSize f k + 1 ≤ 65536 * u) :
    Does (Script.byValues f t) c (j + u) fun d w => Has d.plan w (heldIn t ρ) n s ∧ d.plan.steps.val ≠ [] :=
  values h hj (by rw [placed, if_neg h1, hf.1, hf.2.1]) hf.2.2 ht hy n0 hc
theorem single {t n} (h1 : t = .Load ∨ t = .Level) (hw : Has c.plan w ρ k (if ρ = .Q ∨ t = .Level then .OnePlain else .OneLanes)) (ht : Takes t ρ k)
    (hy : gives t c.plan.terms.slots.val ρ k = (s, n)) (n0 : 0 < n) (hc : 2 * (k + 1) + 3 * (n + 1) + 1 ≤ 65536 * u) :
    Does (Script.byValues (Script.linear w) t) c (j + u) fun d w => Has d.plan w (heldIn t ρ) n s ∧ d.plan.steps.val ≠ [] := by
  have e1 : (firstOf c.plan [w]).ring = ρ := hw.2.1
  have e2 : (firstOf c.plan [w]).count.val = k := hw.2.2.1
  refine values h hj (by simp only [placed, if_pos h1, Script.linear, Option.toList_some, e1, e2]; rfl) ?_ ht hy n0 (by simpa [Script.linear, starSize] using hc)
  exact ⟨⟨w, rfl, hw.1⟩, by simp, trivial, hw.2.2.2⟩
theorem lift {m : ℕ} {f : Option large_engine.program.Form} (hρ : ρ = .Small ∨ ρ = .Wide) (hm : 1 ≤ m ∧ m ≤ bitsOf ρ)
    (hf : ∀ g ∈ f, Fine c.plan g .Bit k False ∧ g.star = none) (k0 : 0 < k) (hc : ((f.getD noForm).products.val.length + 9) * (k + 1) + 3 ≤ 65536 * u) :
    Does (Script.lift ρ m f k) c (j + u) fun d l =>
      Has d.plan l.bit .Bit k .Lanes ∧ Has d.plan l.factors.1 ρ k .Lanes ∧ Has d.plan l.factors.2 ρ k .Lanes ∧ l.loose.val = bitsOf ρ - m := by
  have kl : k < 2 ^ 64 := by nlinarith
  have v : (word k).val = k := word_val kl
  have vm : (word m).val = m := word_val (by have : bitsOf ρ ≤ 104 := by cases ρ <;> simp [bitsOf]
                                             omega)
  have sz : starSize (f.getD noForm) k = 0 := by
    cases f with
    | none => rfl
    | some g => simp [starSize, (hf g rfl).2]
  obtain ⟨-, nl, -⟩ := h.facts
  obtain ⟨r, code, d, x1, x2, x3, x4, x5, x6, x7, x8, -, -, hd, e1, e2, e3, e4, e5, e6, e7, e8, e⟩ := Build.lift_run ρ (word m) f k c
  rw [ruled_true c ⟨hρ, vm.symm ▸ hm.1, vm.symm ▸ hm.2, fun g hg => ⟨(hf g hg).1.2.2, (hf g hg).1.1, (hf g hg).1.2.1, (hf g hg).2⟩⟩] at hd
  have add {ρ op r} {a : Program} {y : Wire × Program} {n} (e : Build.addNode ρ k .Lanes op r a = y)
      (p : a.refused = false ∧ a.plan.nodes.val.length < n ∧ a.plan.tests.val = []) (hn : n < 2 ^ 40) :
      (y.2.refused = false ∧ y.2.plan.nodes.val.length < n + 1 ∧ y.2.plan.tests.val = []) ∧ (Plain op → Has y.2.plan y.1 ρ k .Lanes ∧
        ∀ {w ρ}, Has a.plan w ρ k .Lanes → Has y.2.plan w ρ k .Lanes) := by
    rw [← e, addNode_run, ruled_true _ k0]
    exact ⟨⟨p.1, by rw [nodes_new (by omega)]; simp; omega, p.2.2⟩, fun o => ⟨has_new (by omega) p.2.2 kl o, has_old (by omega) p.2.2 o⟩⟩
  obtain ⟨p2, -⟩ := add e2 (n := 2 ^ 34) (by rw [← e1, hd]; exact ⟨h.1, nl, h.tests⟩) (by omega)
  have q3 : x3.2.refused = x2.2.refused ∧ x3.2.plan.nodes = x2.2.plan.nodes ∧ x3.2.plan.tests = x2.2.plan.tests := by
    rw [← e3]; unfold Build.zeroWords; split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨p4, -⟩ := add e4 (q3.1 ▸ q3.2.1 ▸ q3.2.2 ▸ p2) (by omega)
  obtain ⟨p5, a5⟩ := add e5 p4 (by omega)
  have q6 : x6.refused = x5.2.refused ∧ x6.plan.nodes = x5.2.plan.nodes ∧ x6.plan.tests = x5.2.plan.tests := by rw [← e6]; exact ⟨rfl, rfl, rfl⟩
  have a6 : Has x6.plan x5.1 ρ k .Lanes := by
    have := (a5 nofun).1
    unfold Has Open IsRoot supplyOf countAt nodeAt at this ⊢
    rwa [q6.2.1, q6.2.2]
  obtain ⟨p7, a7⟩ := add e7 (q6.1 ▸ q6.2.1 ▸ q6.2.2 ▸ p5) (by omega)
  obtain ⟨p8, a8⟩ := add e8 p7 (by omega)
  replace a7 := a7 nofun
  replace a8 := a8 nofun
  refine h.call (a := (Build.lift ρ (word m) f k c).1) (.lift ρ (word m) f k) (by simp only [Call.cost, sz]; exact hc) hj (fun y => ?_)
    (d := (Build.lift ρ (word m) f k c).2) rfl (e ▸ p8.1) ?_
  · have := ((Build.calls_holds W.out).2 c).2.2.2.2.2.2.2.2.2.2.2.1 ρ (word m) f (word k)
    rw [v] at this; exact this y
  · have : bitsOf ρ ≤ 64 := by rcases hρ with rfl | rfl <;> simp [bitsOf]
    rw [e]
    exact ⟨a8.1, a8.2 (a7.2 a6), a8.2 a7.1, by rw [vm, word_val (by omega)]; omega⟩

end Refine.FrazilLarge.Plans
