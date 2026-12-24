import LargeTables.Witness.Gates.Key

/-! # Written circuits for kits, keys and comparisons -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Classical LargeTables.Run
open MoulinCores.Run MoulinCores.Run.Tables MoulinCores.Circuits MoulinTables.Run.Kit
namespace Gates

abbrev In := Fin 64 ⊕ Bool × Fin 64
/-- One chain of 64 carries for each comparison. -/
@[reducible] def chains : Circuit Unit In where
  Gate := Bool × Fin 64
  layer g := g.2 + 1
  depth := 64
  form g := belowForm (fun j => .inl (.inl j)) (fun j => .inr (g.1, j)) (filled fun j => .inl (.inr (g.1, j))) g.2
theorem chains_layered : chains.Layered := fun g => ⟨Nat.succ_pos _, g.2.2, reads_below (fun _ => trivial) (reads_filled (fun _ => trivial) _)
  fun j e => show j.val + 1 < g.2.val + 1 by omega⟩
@[reducible] def compare : CompareGates := ⟨chains, .var (false, Fin.last 63) + .var (true, Fin.last 63)⟩
theorem carry_of {V : Type} {n : ℕ} (W : V → Bit) (a b c : Fin (n + 1) → V) (h : ∀ i : Fin (n + 1), W (c i) = (belowForm a c (filled b) i).value () W) :
    W (c (Fin.last n)) = if number (fun i => W (a i)) < number (fun i => W (b i)) then 1 else 0 := by
  have := value_below (value_filled b) h (n + 1) le_rfl
  rwa [link, dif_pos (by omega), Lin.value_var, below_eq, ← number_eq, ← number_eq] at this
theorem last_carry (x : Fin 64 → Bit) (y : Bool × Fin 64 → Bit) (c : Bool) : chains.wires () (Sum.elim x y) (.inr (c, Fin.last 63)) =
    if number x < number (fun b => y (c, b)) then 1 else 0 :=
  carry_of (chains.wires () (Sum.elim x y)) (fun j => .inl (.inl j)) (fun j => .inl (.inr (c, j))) (fun j => .inr (c, j))
    fun i => Circuit.gate_value chains_layered () _ (c, i)
/-- **Two chains of carries** give the sum of the two comparisons. -/
theorem compare_ok : compare.Ok ∧ compare.gates.Within 128 64 1 2 :=
  ⟨⟨chains_layered, fun x y => by rw [Lin.value_add, Lin.value_var, Lin.value_var]; exact congrArg₂ _ (last_carry x y false) (last_carry x y true)⟩,
    by simp [Fintype.card_prod], le_rfl, fun _ => small_below (Nat.succ_le_succ (len_filled ..))⟩
theorem within_up {I : Type} {c : Circuit Unit I} {g d k n g' d' k' n'} (h : c.Within g d k n) (a : g ≤ g') (b : d ≤ d') (e : k ≤ k') (f : n ≤ n') :
    c.Within g' d' k' n' := ⟨h.1.trans a, h.2.1.trans b, fun x => small_up (h.2.2 x) e f⟩
end Gates
open Gates

/-- **Written circuits meet the premises on kits, keys and comparisons,** within the caps. -/
theorem gatesExist : GatesExist := by
  obtain ⟨k, ok, d, t, l, -, c, -⟩ := exists_kit
  refine ⟨⟨⟨k.drawn, k.toss, k.low, k.above, k.cells, fun j => ⟨[], k.verdict j⟩⟩, ⟨ok.layered, ok.coin, fun b β j => ?_⟩, d.trans_le (by norm_num),
    within_up t (by norm_num) (by norm_num) le_rfl (by norm_num), within_up c (by norm_num) (by norm_num) le_rfl (by norm_num),
    fun i => (l i).1.trans (by norm_num), fun _ => Nat.zero_le _⟩,
    ⟨key, key_ok.1, rfl, within_up key_ok.2.2.1 (by norm_num) (by norm_num) le_rfl (by norm_num), fun i => (key_ok.2.2.2 i).1.trans (by norm_num)⟩,
    compare, compare_ok.1, within_up compare_ok.2 (by norm_num) le_rfl (by norm_num) (by norm_num)⟩
  simp only [Quad.value, List.map_nil, List.sum_nil, zero_add]
  exact ok.verdict b β j

end LargeTables.Witness
