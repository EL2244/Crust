import Consensus.Witness.Control
import Consensus.Proof.Items
/-! # Runs with items on the toy suite -/
noncomputable section
namespace Consensus.Witness.Items
open Common Consensus.Items Control

abbrev G := chain 2 b0
/-- Member 0 of the first term posts the key with this byte. -/
def post (key : Fin 256) : Check := ⟨T0, 0, 5, [key], [0], [(ascii "simplex-lists/data", [key])]⟩
def start : Moves := (draws 5 ++ [(Call.launch b0, none)] : Log).reverse.map fun x => (.inl x.1, x.2)
def signed (key : Fin 256) : Moves := (.inl (.other 0 ((post key).message G)), some [0]) :: start
theorem passes (key : Fin 256) (log : Moves) : Items.Allowed G log (.inr (post key)) :=
  ⟨show T0.Fits toy by decide +kernel, show (3 : Fin 256) < 5 by decide, show 0 < T0.size by decide, rfl⟩
theorem one_check {key : Fin 256} {log : Moves} (h : ∀ x ∈ log, ∃ c, x.1 = .inl c) {c r early}
    (s : (.inr c, r) :: early <:+ (.inr (post key), none) :: log) : c = post key ∧ early = log := by
  rcases List.suffix_cons_iff.1 s with e | e
  · cases e; exact ⟨rfl, rfl⟩
  · obtain ⟨_, x⟩ := h _ (e.subset List.mem_cons_self); cases x
theorem calls_start : ∀ x ∈ start, ∃ c, x.1 = .inl c := fun x hx => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩
theorem calls_signed (key) : ∀ x ∈ signed key, ∃ c, x.1 = .inl c := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  exacts [⟨_, rfl⟩, calls_start x hx]
theorem holds_zero {log : Log} {i} (e : keys log = [[0], [1], [2], [3], [4]]) (h : Holds log T0 0 i) : i = 0 := by
  obtain ⟨m, a, b⟩ := h
  cases a
  rw [e] at b
  rcases i with _ | _ | _ | _ | _ | i <;> simp_all

/-- A post that its key has signed passes, is not false, and names an honest key. -/
theorem truePost : Items.Allowed G (signed 4) (.inr (post 4)) ∧ ¬ FalseItem G ((.inr (post 4), none) :: signed 4) ∧
    [4] ∈ keys (view (signed 4)) := by
  refine ⟨passes _ _, ?_, by decide +kernel⟩
  rintro ⟨c, r, early, i, s, h, -, no⟩
  obtain ⟨rfl, rfl⟩ := one_check (calls_signed 4) s
  cases holds_zero (by decide +kernel) h
  exact no ⟨_, List.mem_cons_self⟩

/-- **A control.** Where signatures can be forged, a post passes that its key never signed. -/
theorem forgedPost : Items.Allowed G start (.inr (post 9)) ∧ FalseItem G ((.inr (post 9), none) :: start) :=
  ⟨passes _ _, post 9, none, start, 0, List.suffix_rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A control.** If an honest key may post any key, a true post names a key that no honest validator drew. -/
theorem foreignPost : ¬ FalseItem G ((.inr (post 9), none) :: signed 9) ∧ [9] ∉ keys (view (signed 9)) := by
  refine ⟨?_, by decide +kernel⟩
  rintro ⟨c, r, early, i, s, h, -, no⟩
  obtain ⟨rfl, rfl⟩ := one_check (calls_signed 9) s
  cases holds_zero (by decide +kernel) h
  exact no ⟨_, List.mem_cons_self⟩

/-- **A control.** Under the toy hash two data of checks collide, and the claim counts it. -/
theorem collides : Collides G [(.inr ⟨T0, 0, 6, [], [0], [([1], [7]), ([2], [7])]⟩, none)] :=
  ⟨([1], [7]), by simp [Items.inputs], ([2], [7]), by simp [Items.inputs], by decide, rfl⟩

end Consensus.Witness.Items
