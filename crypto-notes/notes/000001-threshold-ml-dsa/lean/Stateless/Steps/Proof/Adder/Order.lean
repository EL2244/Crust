import Stateless.Steps.Statement.Adder
/-! # The order and the counts of the four circuits

`Ordered` and `Counts` are checks on the four plans as data. `Circuit.Order` spells the order out as facts on wires and openings, and
`Circuit.Meets` states the equations that the values of wires and openings meet in a run that follows the steps. -/
namespace Stateless.Steps
open Nunatak.Adder (Bit bit)

/-- **Ordered.** -/
theorem ordered : Ordered := by
  intro k plan
  cases k <;> cases plan <;> decide +kernel

/-- **Counts.** -/
theorem counts : Counts := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun k plan => ?_⟩
  cases k <;> cases plan <;> decide +kernel

namespace Circuit
variable (C : Circuit)

/-- The round in which wire `w` is made, and `E + 2` past the last wire. -/
def round (w : ℕ) : ℕ := (C.gates[w]?.map (·.1)).getD (C.E + 2)

/-- The order of a circuit, as facts. -/
structure Order : Prop where
  sum : ∀ {w n ws}, C.gates[w]? = some (n, .sum ws) → ∀ x ∈ ws, x < w ∧ C.round x ≤ n
  deal : ∀ {w n y z l}, C.gates[w]? = some (n, .deal y z l) → n ≤ C.E ∧ ∀ x ∈ y ++ z ++ l, x < w ∧ C.round x ≤ n
  opens : ∀ {j : ℕ} {o : Opening}, C.opens[j]? = some o → 1 ≤ o.round ∧ o.round ≤ C.E + 1 ∧
    (∀ t ∈ o.val.terms, C.round t.1 < o.round) ∧ C.gates[o.mask]? = some (o.round, .mask) ∧
    (o.round = C.E + 1 ↔ C.opens.length - C.κ ≤ j)
  nodup : (C.opens.map (·.mask)).Nodup
  gates_le : C.gates.length ≤ 256
  κ_le : C.κ ≤ 4

variable {C}
theorem round_of {w n : ℕ} {g : Gate} (h : C.gates[w]? = some (n, g)) : C.round w = n := by simp [round, h]

theorem order_of (h : C.ordered = true) : C.Order := by
  simp only [ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hg, ho⟩, hn⟩, hl⟩, hk⟩ := h
  refine ⟨fun {w n ws} e x hx => ?_, fun {w n y z l} e => ?_, fun {j o} e => ?_, hn, hl, hk⟩
  · have := hg ((n, .sum ws), w) (List.mem_zipIdx_iff_getElem?.2 e)
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this x hx
  · have := hg ((n, .deal y z l), w) (List.mem_zipIdx_iff_getElem?.2 e)
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ho (o, j) (List.mem_zipIdx_iff_getElem?.2 e)
    refine ⟨h1, h2, h3, ?_, by simpa using h5⟩
    split at h4
    · rename_i n e'; rw [e']; simp only [beq_iff_eq] at h4; rw [h4]
    · cases h4

/-- At most 256 openings, since each has a mask of its own. -/
theorem Order.opens_le (hO : C.Order) : C.opens.length ≤ 256 := by
  have h : (C.opens.map (·.mask)).toFinset ⊆ Finset.range 256 := fun w hw => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ho
    have := (List.getElem?_eq_some_iff.1 (hO.opens hj).2.2.2.1).1
    have := hO.gates_le
    simp only [Finset.mem_range]; omega
  have := Finset.card_le_card h
  rwa [List.toFinset_card_of_nodup hO.nodup, List.length_map, Finset.card_range] at this

/-- The values `v` of wires and `e` of openings meet the equations of the circuit on the inputs `I_A`, `I_B` and `r`. -/
structure Meets (C : Circuit) (iA iB r : ℕ) (v e : ℕ → Bit) : Prop where
  inA : ∀ {w n i}, C.gates[w]? = some (n, .inA i) → v w = bit iA i
  inB : ∀ {w n i}, C.gates[w]? = some (n, .inB i) → v w = bit iB i
  sum : ∀ {w n ws}, C.gates[w]? = some (n, .sum ws) → v w = (ws.map v).sum
  deal : ∀ {w n y z l}, C.gates[w]? = some (n, .deal y z l) → v w = (y.map v).sum * (z.map v).sum + (l.map v).sum
  opens : ∀ {j : ℕ} {o : Opening}, C.opens[j]? = some o → e j = o.val.const r (C.before o.round e) +
    (o.val.terms.map fun t => t.2 r (C.before o.round e) * v t.1).sum + v o.mask
end Circuit

theorem order (k : Kind) (plan : Bool) : (circuitOf k plan).Order := Circuit.order_of (ordered k plan)
end Stateless.Steps
