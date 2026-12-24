import MoulinUnaided.Statement.WireKeys
/-! # The premises on keys can be met -/
noncomputable section
namespace MoulinUnaided.Witness
open Classical Common Common.Channels Common.Threshold

/-- Two hosts, with one slot in each direction. -/
abbrev twoSlots : Slots := ⟨2, 2, id, Fin.rev, Fin.rev_rev, by decide⟩
/-- **A pair can have its slots.** The key of parties 0 and 1 in session 0 comes from the exchange, and handles stay distinct. -/
def SlotsMeet : Prop := ∀ f, ∃ slot : (suite f).Handle → Option (Fin twoSlots.n), (slot ((0, false), 0, 1)).isSome ∧
  ∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (twoSlots.back s) = min s' (twoSlots.back s') → h = h'
/-- **The premise on handles refuses a pair of slots that serves two keys**, also through its two directions. -/
def SlotsShared : Prop := ∀ f, let slot : (suite f).Handle → Option (Fin twoSlots.n) := fun h => some (if h.1.2 then (0 : Fin 2) else 1)
  ¬ ∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (twoSlots.back s) = min s' (twoSlots.back s') → h = h'
/-- **An adversary that takes a step meets the budget** of one step, and not that of none. -/
def StepsMeet : Prop := ∀ f Q, ∃ A, Steps f Q A 1 ∧ ¬ Steps f Q A 0
theorem slots_meet : SlotsMeet := fun _ => ⟨fun h => if h = ((0, false), 0, 1) then some (0 : Fin 2) else none, by simp, fun h h' s a s' b _ => by
  dsimp only at a b; split_ifs at a b with c c' <;> first | exact c.trans c'.symm | (cases b; done) | cases a⟩
theorem slots_shared : SlotsShared := fun _ h => nomatch h ((0, true), 0, 0) ((0, false), 0, 0) _ rfl _ rfl rfl
theorem steps_meet : StepsMeet := fun _ _ =>
  ⟨fun _ => .ask (.step 0 0 (.inl (.other (.keygen 0)))) fun _ => .ret ⟨⟨default, 0, ∅, 0⟩, [], ⟨[], 0, fun _ => false⟩⟩,
    ⟨by norm_num, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩,
    fun h => absurd (h.2.1 ((), fun _ => none)).1 (Nat.not_succ_le_zero 0)⟩
end MoulinUnaided.Witness
