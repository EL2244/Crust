import Rep3.Protocol.CheckLinear
/-! A reshare reads only the operands and the parts that exist. -/
namespace Faest.Shamir.Cpl
open Rep3 Rep3.Three Rep3.Three.Chk

theorem on_sum_parts {S : Cell → Prop} {p : Plan} {ps : List Product} (hp : p.Valid ps) (hS : HasOperands S) (T) {s slot}
    (hs : s ≤ p.folds.length) (hm : slot ∈ p.slots s) (h : s = p.folds.length → ∀ l, l < 2 * p.length → S (.part l)) : ∀ q ∈ p.sum T s slot, On2 S q := by
  obtain ⟨a, b⟩ := slot
  cases s with
  | zero => exact on_gridPairs hp hS _ _ _
  | succ j =>
    have uv := on_uv hp hS T (j := j) fun e => by omega
    have m := mem_slots.1 hm
    have k {i} (hi : p.first j ≤ i) {l} (hl : l ∈ List.range (p.fold j).length) : On2 S (p.part T j (p.claim T j).uv i l) := by
      cases i with
      | zero =>
        have e := last_of_first hi
        have : (p.fold j).length = p.length := by rw [Plan.length, ← e, Nat.add_sub_cancel]
        have := List.mem_range.1 hl
        exact ⟨(on_cell (h e l (by omega))).scale _, on_cell (h e _ (by omega))⟩
      | succ i => exact on_pairAt uv _
    have A := @k a m.1
    have B := @k b (by omega)
    simp only [Plan.sum]; split
    · exact List.forall_mem_map.2 fun l x => A x
    · exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun l x => ⟨(A x).1, (B x).2⟩, List.forall_mem_map.2 fun l x => ⟨(B x).1, (A x).2⟩⟩

theorem inner_sum_congr {p : Plan} {ps : List Product} (hp : p.Valid ps) (T) {s slot} (hs : s ≤ p.folds.length) (hm : slot ∈ p.slots s)
    {M N : Memory} (hx : ∀ t, M (.x t) = N (.x t) ∧ M (.y t) = N (.y t)) (h : s = p.folds.length → ∀ l, l < 2 * p.length → M (.part l) = N (.part l)) :
    inner (p.sum T s slot) M = inner (p.sum T s slot) N :=
  total_congr fun q m => by
    have := on_sum_parts (S := fun c => M c = N c) hp hx T hs hm h q m
    rw [this.1.reads M N fun _ => id, this.2.reads M N fun _ => id]

end Faest.Shamir.Cpl
