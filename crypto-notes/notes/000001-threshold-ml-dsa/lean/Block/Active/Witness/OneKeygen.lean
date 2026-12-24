import Block.Active.Statement.Game
/-! # One key generation enters

The cap on tries of `AtCaps` counts starts of key generation and resharing in the engine. The hand-over after the engine's final check takes the first key
generation and drops each later one, whether or not the parties kept the first key. -/
noncomputable section
namespace MoulinBlock.Active.Witness
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open Block.Joined.Layout (coinOf)

/-- **The first key generation on a fit committee and a free number is taken, and it spends the one place.** The place stays spent under each step of the
resource, and then the hand-over of the game on real messages leaves the store as it is for each key generation. -/
def OneKeygen : Prop := ∀ [Params] (Q : Caps) (C : Finset ℕ),
  (∀ tr b sid c, b.count ≤ (0, Q.resharings, Q.blocks) → b.named sid = none → Block.Fit (· ∈ C) c → Takes Q tr C b sid (.keygen c)) ∧
  (∀ tr b sid c, Takes Q tr C b sid (.keygen c) → 1 ≤ (enrol Q tr C b sid (.keygen c)).count.1) ∧
  (∀ tr b sid t, 1 ≤ b.count.1 → 1 ≤ (enrol Q tr C b sid t).count.1) ∧
  (∀ (b : Prep) i sid new f k, (b.join sid).count = b.count ∧ (b.give i sid new f).count = b.count ∧ (b.toss sid k).count = b.count) ∧
  (∀ tr b sid c, 1 ≤ b.count.1 → ¬ Takes Q tr C b sid (.keygen c)) ∧
  ∀ (Z : Members) R v e (w : Store Z C R) c, 1 ≤ w.1.1.count.1 → taskOf (named v e.t).key (coinOf e.told) e.t = .keygen c →
    around Q Z C R (.enter v e) w = pure (some (), w)

theorem spent [Params] (Q : Caps) (C : Finset ℕ) (tr : Bool) (b : Prep) (sid : ℕ) (c) (h : 1 ≤ b.count.1) : ¬ Takes Q tr C b sid (.keygen c) := by
  rintro ⟨h₁, h₂⟩
  simp only [enrol, Prep.name] at h₂
  split_ifs at h₂ with _ h₃ h₃
  all_goals first
    | (have : b.count.1 + 1 ≤ 1 := h₃.2.2.1.1; omega)
    | simp [h₁] at h₂

theorem one_keygen : OneKeygen := by
  intro _ Q C
  refine ⟨fun tr b sid c hb hn h => ⟨hn, ?_⟩, fun tr b sid c ⟨h₁, h₂⟩ => ?_, fun tr b sid t h => ?_, fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩,
    fun tr b sid c => spent Q C tr b sid c, fun Z R v e w c h ht => ?_⟩
  · simp only [enrol, Prep.name]
    rw [if_pos ⟨hn, h, ⟨Nat.succ_le_succ hb.1, hb.2.1, hb.2.2⟩, trivial⟩]
    simp
  · simp only [enrol, Prep.name] at h₂ ⊢
    split_ifs at h₂ ⊢ <;> first | exact Nat.le_add_left _ _ | simp [h₁] at h₂
  · simp only [enrol, Prep.name]
    split_ifs <;> first | exact h | exact h.trans (Nat.le_add_right _ _)
  · simp only [around, ht, spent Q C false _ _ c h, if_false, ite_self]
end MoulinBlock.Active.Witness
