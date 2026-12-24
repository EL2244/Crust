import LedgerRules.ProofTowerChain
/-! The hypotheses of Chain.sound hold together: an injective pairing as the hash, one merge over two batches, one lift. -/
namespace LedgerRules.Chain.Example
/-- words are binary trees; the hash of (a, b) is the node (a, b), and the empty chain is a leaf -/
inductive T | leaf (n : Nat) | node (a b : T)
open T
def H (a b y : T) : Prop := y = node a b
/-- anchor 1 lifts to anchor 2 -/
def Up (a b : T) : Prop := a = leaf 1 ∧ b = leaf 2
theorem inj (a b a' b' y) (h : H a b y) (k : H a' b' y) : a = a' ∧ b = b' := by cases h; cases k; exact ⟨rfl, rfl⟩
theorem nz (a b) : ¬ H a b (leaf 0) := nofun
/-- the cell of payment D, proved under anchor a, and its word -/
def cell (D a : Nat) : T × T := (node (leaf D) (leaf a), leaf (D + 1))
def word (D : Nat) : T := node (leaf D) (leaf (D + 1))
/-- only the two cells have evidence -/
def ev (y : T × T) : Prop := y = cell 10 1 ∨ y = cell 20 2
/-- a batch of one cell under its own anchor -/
def batch (D a : Nat) : T := node (node (leaf 0) (word D)) (leaf a)
theorem base {D a} (h : ev (cell D a)) : Base (leaf 0) H Up ev (batch D a) :=
  ⟨[cell D a], ⟨[word D], _, _, .cons .nil rfl, rfl, fun _ m => by
    cases List.mem_singleton.1 m; exact ⟨_, leaf a, _, _, .head _, rfl, rfl, .inl rfl⟩⟩,
    fun _ m => by cases List.mem_singleton.1 m; exact h⟩
/-- the merged chain holds both words -/
def top : T := node (node (leaf 0) (word 10)) (word 20)
theorem merged : Tr (leaf 0) H Up (Base (leaf 0) H Up ev) 1 (node top (leaf 2)) :=
  ⟨batch 10 1, batch 20 2, ⟨[word 20, word 10], _, _, _, _, _, _, .cons (.cons .nil rfl) rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩, .inl rfl,
    fun _ m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr (.top rfl)
      · cases List.mem_singleton.1 m; exact .inl (.top rfl)⟩, base (.inl rfl), base (.inr rfl)⟩
/-- the first word is met one link below the end of the chain -/
theorem met : In H top (word 10) := .low rfl (.top rfl)
/-- a word outside the chain is not met -/
theorem not_met : ¬ In H top (word 30) := fun h => by
  have := h.mem inj nz (l := [word 20, word 10]) (.cons (.cons .nil rfl) rfl)
  simp [word] at this
/-- anchor 1 is one lift below anchor 2, and not above it -/
theorem lifted : Le Up 1 (leaf 1) (leaf 2) ∧ ∀ k, ¬ Le Up k (leaf 2) (leaf 1) :=
  ⟨.step (.refl 0 _) ⟨rfl, rfl⟩, fun _ h => by cases h with | step _ u => cases u.2⟩
/-- sound at this tower: the first word has evidence, under an anchor other than the statement's -/
theorem sound_met : ∃ a v, ev (v, leaf 11) ∧ H (leaf 10) a v ∧ Le Up 2 a (leaf 2) ∧ a ≠ leaf 2 := by
  obtain ⟨a, v, e, h, l⟩ := sound inj nz (D := leaf 10) (s := leaf 11) rfl 1 _ _ _ merged rfl met
  refine ⟨a, v, e, h, l, ?_⟩
  rintro rfl; cases h; rcases e with e | e <;> cases e
end LedgerRules.Chain.Example
#print axioms LedgerRules.Chain.Example.sound_met
