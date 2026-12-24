import Refine.Ogive.Proof.Circuit.Base
import Refine.Ogive.Proof.Desk.Tools
/-! # The calls that read a program -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ogive
open Common hiding fixed
variable [X : ogive.Ext] {x : circuit.Program} {c : Program}

omit X in
theorem Program.width_le (c : Program) (layer : ℕ) : c.width layer ≤ c.gates.length :=
  (List.length_filter_le ..).trans (by simp)
omit X in
theorem Program.Sound.gate (hc : c.Sound) {t : ℕ} (ht : t < c.gates.length) : c.gates[t]! < c.ops.length := by
  rw [getElem!_pos c.gates t ht]; exact (hc.gates.2 _ (List.getElem_mem ht)).1
theorem program_width_spec (h : IsProgram x c) (hc : c.Sound) (layer : Usize) :
    circuit.Program.width x layer ⦃ r => r.val = c.width layer.val ⦄ := by
  obtain ⟨rfl, -⟩ := h
  have big := usize_big
  have sz := hc.sizes
  have lg : (programOf x).gates.length = x.gates.val.length := nats_length _
  have ll : (programOf x).layer.length = x.layer.val.length := nats_length _
  unfold circuit.Program.width circuit.Program.width_loop
  refine index_loop _ (fun i (n : Usize) => n.val = ((List.range i).filter fun t =>
    (programOf x).layer[(programOf x).gates[t]!]! = layer.val).length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e hn
    have hi : i.val < x.gates.val.length := by simpa using hi
    have le : n.val ≤ i.val := hn ▸ (List.length_filter_le ..).trans (by simp)
    have gt := hc.gate (lg ▸ hi)
    simp only [circuit.Program.width_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (Desk.vec_index _ i hi) fun g hg => ?_
    have eg : (programOf x).gates[i.val]! = g.val := by rw [hg]; exact Desk.nats_get _ hi
    refine spec_bind (Desk.vec_index _ g (by omega)) fun l hl => ?_
    have el : (programOf x).layer[g.val]! = l.val := by rw [hl]; exact Desk.nats_get _ (by omega)
    have eb : (core.convert.num.FromUsizeBool.from (decide (l = layer))).val = if l.val = layer.val then 1 else 0 := by
      by_cases d : l = layer
      · simp [d, core.convert.num.FromUsizeBool.from]
      · simp [d, core.convert.num.FromUsizeBool.from, mt UScalar.eq_of_val_eq d]
    step as ⟨m, hm⟩
    · rw [eb]; split <;> omega
    refine ⟨m, rfl, ?_⟩
    rw [hm, eb, hn, List.range_succ, List.filter_append, List.length_append, List.filter_singleton, eg, el]
    split <;> rename_i d <;> simp only [d, decide_true, decide_false, cond_true, cond_false] <;> rfl
  · intro it it' n e hn
    simp only [circuit.Program.width_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨n, rfl, by rw [hn, Program.width, Program.inLayer, lg]; simp⟩
theorem products_spec (h : IsProgram x c) (hc : c.Sound) (t : Usize) (ht : t.val < c.gates.length) :
    circuit.Program.products x t ⦃ r => r.val.map factorsOf = c.products t.val ⦄ := by
  obtain ⟨rfl, -, hn⟩ := h
  have gt := hc.gate ht
  have lg : (programOf x).gates.length = x.gates.val.length := nats_length _
  have lo : (programOf x).ops.length = x.ops.val.length := List.length_map _
  unfold circuit.Program.products
  refine spec_bind (Desk.vec_index _ t (lg ▸ ht)) fun g hg => ?_
  have eg : (programOf x).gates[t.val]! = g.val := by rw [hg]; exact Desk.nats_get _ (lg ▸ ht)
  refine spec_bind (Desk.vec_at _ g (by omega)) fun o ho => ?_
  have eo : (programOf x).ops[g.val]! = opOf o := by simp [programOf, List.getElem!_eq_getElem?_getD, ho]
  unfold Program.products
  rw [eg, eo]
  cases o <;> exact (spec_ok _).2 (by simp [opOf, hn])
theorem slots_spec (h : IsProgram x c) (hc : c.Sound) : circuit.Program.slots x ⦃ r => r.val = c.slots ⦄ := by
  have big := usize_big
  have sz := hc.sizes.2.2.2.2.1
  have lg : c.gates.length = x.gates.val.length := h.1 ▸ nats_length _
  unfold circuit.Program.slots circuit.Program.slots_loop
  refine index_loop _ (fun i (n : Usize) => n.val = (upTo i fun t => 2 * (c.products t).length).sum) _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro i it it' n hi e hn
    have hi : i.val < c.gates.length := by simpa [lg] using hi
    have le : (upTo (i.val + 1) fun t => 2 * (c.products t).length).sum ≤ c.slots :=
      ((List.range_sublist.2 hi).map _).sum_le_sum (by simp)
    have sc : (upTo (i.val + 1) fun t => 2 * (c.products t).length).sum = n.val + 2 * (c.products i.val).length := by
      rw [hn]; simp [upTo, List.range_succ]
    simp only [circuit.Program.slots_loop.body, e, bind_tc_ok]
    refine spec_bind (products_spec h hc i hi) fun s hs => ?_
    have ls : s.val.length = (c.products i.val).length := by rw [← hs, List.length_map]
    step as ⟨a, ha⟩
    step as ⟨m, hm⟩
    exact ⟨m, rfl, by scalar_tac⟩
  · intro it it' n e hn
    simp only [circuit.Program.slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨n, rfl, by rw [hn, Program.slots, lg]; simp⟩
end Refine.Ogive
