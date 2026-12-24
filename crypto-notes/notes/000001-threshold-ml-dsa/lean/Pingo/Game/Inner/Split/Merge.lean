import Pingo.Game.Inner.Split.Home
import Pingo.Game.Inner.Split.View

/-! # Pingo: the tapes as the names read them

Each cell is read through `merge` under the layout of its name. For each ledger these tapes are uniform. -/
noncomputable section
namespace Pingo.Game.Splitting
open Classical Finset Function
open Common Coin Relation
open scoped ENNReal
variable {Γ : Family} (C : Finset (Party Γ))

/-- The tapes, where a cell with a registered name is read under the layout of its name. -/
def sight (l : Ledger Γ) (z : Tapes Γ × Hid Γ) : Tapes Γ := fun G c => (home l c).elim (z.1 G c) fun L => merge C L z.1 z.2 G c
/-- Where `merge` reads the cell of a group. -/
def spot (L : Layout Γ) (G : Finset (Party Γ)) : Finset (Party Γ) ⊕ Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ :=
  if ¬ Disjoint G C then .inl G
  else if e : ∃ U, G = L.group U then .inr (.inl e.choose)
  else if e : ∃ p : Place Γ × Place Γ, p.1 < p.2 ∧ G = {L.S p.1, L.S p.2} then .inr (.inr e.choose) else .inl G
theorem merge_spot (L : Layout Γ) (T : Tapes Γ) (H : Hid Γ) (G c) : merge C L T H G c = (spot C L G).elim (T · c) (H c) := by
  unfold merge spot; split_ifs <;> rfl
theorem spot_injective (L : Layout Γ) : Injective (spot C L) := by
  refine LeftInverse.injective (g := Sum.elim id (Sum.elim L.group fun p => {L.S p.1, L.S p.2})) fun G => ?_
  unfold spot; split_ifs with _ e e
  · exact e.choose_spec.symm
  · exact e.choose_spec.2.symm
  all_goals rfl
theorem merge_meets (L : Layout Γ) (T : Tapes Γ) (H : Hid Γ) {G} (h : ¬ Disjoint G C) (c) : merge C L T H G c = T G c := if_pos h
theorem sight_meets (l : Ledger Γ) (z) {G} (h : ¬ Disjoint G C) (c) : sight C l z G c = z.1 G c := by
  unfold sight; cases home l c
  · rfl
  · exact merge_meets C _ _ _ h c
theorem sight_home {l : Ledger Γ} (z) (G) {c L} (h : home l c = some L) : sight C l z G c = merge C L z.1 z.2 G c := by
  unfold sight; rw [h]; rfl

theorem sight_unif (l : Ledger Γ) : (Common.unif (Tapes Γ × Hid Γ)).map (sight C l) = Common.unif (Tapes Γ) := by
  refine ext_mean fun F => ?_
  let u : Tapes Γ × Hid Γ ≃ ((c : Cell Γ) → (Finset (Party Γ) ⊕ Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ) → c.Ans) :=
    ⟨fun z c => Sum.elim (z.1 · c) (z.2 c), fun f => (fun G c => f c (.inl G), fun c i => f c (.inr i)), fun _ => rfl,
      fun f => by funext c i; cases i <;> rfl⟩
  let v : Tapes Γ ≃ ((c : Cell Γ) → Finset (Party Γ) → c.Ans) := Equiv.piComm _
  let s (c : Cell Γ) (G : Finset (Party Γ)) := (home l c).elim (.inl G) (spot C · G)
  have hs c : Injective (s c) := by
    unfold s; cases home l c
    · exact Sum.inl_injective
    · exact spot_injective C _
  have e z : sight C l z = v.symm fun c G => u z c (s c G) := by
    funext G c
    show sight C l z G c = u z c (s c G)
    unfold sight s; cases home l c
    · rfl
    · exact merge_spot ..
  have := Fintype.ofEquiv _ u
  have := Fintype.ofEquiv _ v
  rw [mean_map]; simp only [e]
  refine (mean_unif_congr u fun f => F (v.symm fun c G => f c (s c G))).trans ?_
  exact (unif_reads s hs fun f => F (v.symm f)).trans (mean_unif_congr v.symm F)
end Pingo.Game.Splitting
