import NistP.Vartime.Recode.Room
/-!
# The invariants of the recoder's loops hold, and what comes out passes the check

`Rows` has the loop of windows, `Merge` that of the merge, `Order` the order of the planned steps, `Passes` the check, `Room` the lengths;
`Loops` puts them together.
-/
namespace NistP.Vartime.Recode
open Isa NistP.Shell

/-- A planner returns the recoder's steps, and their number under the mask of the check. -/
theorem planFull_of {c : SlotParams} {rows : List ℕ} {x y : List W} {count widths signs : W} {k : ℕ → W} (hc : Ours c)
    (hr : rows = [0, 2] ∨ rows = [0, 1, 2, 3]) (ek : k = word (sub x 256 (4 * c.stride))) (ew : widths = word x (256 + 4 * c.stride))
    (es : signs = word x (257 + 4 * c.stride)) (hy : word y 256 = count &&& mask (slotCheck c rows (sub y 0 c.most) count k widths signs))
    (h : Suits c rows k widths → (planned c rows k widths signs).length ≤ c.most → count.toNat = (planned c rows k widths signs).length ∧
      ∀ i < count.toNat, word y i = unkey (keyed ((planned c rows k widths signs).getD i default))) : PlanFullRel c rows x y := by
  rw [PlanFullRel, ← ek, ← ew, ← es]
  refine ⟨?_, fun s m => ?_⟩
  · cases e : slotCheck c rows (sub y 0 c.most) count k widths signs <;> rw [e] at hy
    · exact .inl (hy.trans BitVec.and_zero)
    · exact .inr (by rw [hy.trans BitVec.and_allOnes, e])
  obtain ⟨n, w⟩ := h s m
  obtain ⟨a, b⟩ := passes (steps := sub y 0 c.most) hc hr s (by rw [length_sub]) n (n ▸ m) fun i hi => by
    rw [sub, seg_getD (by omega), Nat.zero_add]; exact w i hi
  have : word y 256 = count := by
    rw [hy]
    by_cases z : count = 0
    · rw [z]; exact BitVec.zero_and
    · rw [b z]; exact BitVec.and_allOnes
  rw [this]
  exact ⟨n, a⟩

/-- Every row holds `2 ^ len - 1`. -/
def ones (c : SlotParams) (len i : ℕ) : W := .ofNat 64 ((2 ^ len - 1) / 2 ^ (64 * (i % c.stride)))

/-- STATUS: P-384 and P-521: the premises of `PlanFullRel` are met, with steps to return, by two numbers `2 ^ bits - 1` and the widths of the method. -/
theorem witness_two {c : SlotParams} (hc : Ours c) {widths signs : W} (hw : widths ∈ widthsTwo c) :
    Suits c [0, 2] (ones c c.bits) widths ∧ (planned c [0, 2] (ones c c.bits) widths signs).length ≤ c.most ∧
      planned c [0, 2] (ones c c.bits) widths signs ≠ [] := by
  obtain ⟨a, b⟩ := room_two (k := ones c c.bits) (signs := signs) hc hw (by rcases hc with rfl | rfl <;> decide +kernel)
  exact ⟨a, b, fun e => absurd ((planned_eq_nil hc a).1 e 0 (by decide) (by decide)) (by rcases hc with rfl | rfl <;> decide +kernel)⟩

/-- STATUS: The same for four numbers `2 ^ (bits / 2) - 1`. -/
theorem witness_four {c : SlotParams} (hc : Ours c) {widths signs : W} (hw : widths ∈ widthsFour c) :
    Suits c [0, 1, 2, 3] (ones c (c.bits / 2)) widths ∧ (planned c [0, 1, 2, 3] (ones c (c.bits / 2)) widths signs).length ≤ c.most ∧
      planned c [0, 1, 2, 3] (ones c (c.bits / 2)) widths signs ≠ [] := by
  obtain ⟨a, b⟩ := room_four (k := ones c (c.bits / 2)) (signs := signs) (l₀ := c.bits / 2) (l₁ := c.bits / 2) hc hw (by omega) (by omega)
    (by omega) (by rcases hc with rfl | rfl <;> decide +kernel)
  exact ⟨a, b, fun e => absurd ((planned_eq_nil hc a).1 e 0 (by decide) (by decide)) (by rcases hc with rfl | rfl <;> decide +kernel)⟩

end NistP.Vartime.Recode
