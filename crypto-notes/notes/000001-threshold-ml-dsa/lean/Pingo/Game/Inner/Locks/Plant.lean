import Pingo.Game.Inner.Locks.Defs
import Pingo.Game.Inner.Ledger.Merge
import Pingo.Game.Inner.Resample

/-! # Pingo: streams planted in a table, and what reads no planted cell -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Coin Relation
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {L : Layout Γ} {T : Tapes Γ} {H H' : Hid Γ}

theorem alike_plant (H : Hid Γ) (t : Streams Γ) : Alike H (plant H t) := fun c h => funext fun z => by
  rcases c with _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> first | rfl | exact (h trivial).elim
theorem Alike.refl (H : Hid Γ) : Alike H H := fun _ _ => rfl
theorem Alike.symm (h : Alike H H') : Alike H' H := fun c n => (h c n).symm
/-- The streams that a table holds. -/
def pull (H : Hid Γ) : Streams Γ
  | ((vw, i), .inl U) => H (.elem (.key vw i)) (.inl U)
  | ((vw, i), .inr (.inl U)) => H (.elem (.blind vw i)) (.inl U)
  | ((vw, i), .inr (.inr p)) => H (.elem (.pad vw i)) (.inr p)
theorem pull_plant (H : Hid Γ) (t : Streams Γ) : pull (plant H t) = t := funext fun ⟨⟨_, _⟩, z⟩ => by
  rcases z with _ | _ | _ <;> rfl
theorem plant_pull (H : Hid Γ) : plant H (pull H) = H := funext fun c => funext fun z => by
  rcases c with _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> rcases z with _ | _ <;> rfl
theorem plant_plant (H : Hid Γ) (t t' : Streams Γ) : plant (plant H t) t' = plant H t' := funext fun c => funext fun z => by
  rcases c with _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> rcases z with _ | _ <;> rfl
theorem mean_plant [Fintype (Hid Γ)] [Nonempty (Hid Γ)] [Fintype (Streams Γ)] [Nonempty (Streams Γ)] (g : Hid Γ → ℝ≥0∞) :
    mean (unif (Hid Γ)) g = mean (unif (Hid Γ)) fun H => mean (unif (Streams Γ)) fun t => g (plant H t) := by
  rw [mean_comm]; exact mean_lens pull plant pull_plant plant_pull plant_plant fun _ H => g H

namespace Alike
variable (h : Alike H H')
include h
theorem merge {c : Cell Γ} (n : ¬ Locked c) (G : Finset (Party Γ)) : merge C L T H G c = merge C L T H' G c := merge_congr (h c n) rfl
theorem cellsAt {c : Cell Γ} (n : ¬ Locked c) (L' : Layout Γ) :
    cellsAt (Pingo.merge C L T H) L' c = cellsAt (Pingo.merge C L T H') L' c := funext fun _ => h.merge n _
theorem pairAt {c : Cell Γ} (n : ¬ Locked c) (L' : Layout Γ) :
    pairAt (Pingo.merge C L T H) L' c = pairAt (Pingo.merge C L T H') L' c := funext fun _ => funext fun _ => h.merge n _
theorem piecesAt (L' : Layout Γ) : piecesAt (Pingo.merge C L T H) L' = piecesAt (Pingo.merge C L T H') L' :=
  funext fun x => funext fun U => by simp only [Pingo.piecesAt, h.cellsAt (c := .piece x) id]
theorem bitsAt (L' : Layout Γ) : bitsAt (Pingo.merge C L T H) L' = bitsAt (Pingo.merge C L T H') L' := by
  funext pid b k p m; exact h.cellsAt (c := .bit ..) id L'
theorem masksAt (L' : Layout Γ) : masksAt (Pingo.merge C L T H) L' = masksAt (Pingo.merge C L T H') L' := by
  funext n p; simp only [Pingo.masksAt, h.piecesAt, h.bitsAt]
theorem foldsAt (L' : Layout Γ) : foldsAt (Pingo.merge C L T H) L' = foldsAt (Pingo.merge C L T H') L' := by
  funext n m; exact h.cellsAt (c := .elem (.fold ..)) id L'
theorem foldMask (L' : Layout Γ) : foldMask (Pingo.merge C L T H) L' = foldMask (Pingo.merge C L T H') L' := by
  funext ct k j m; simp only [Game.foldMask, h.cellsAt (c := .elem (.fold ct k (L'.S j) m)) id]
theorem known (L' : Layout Γ) : known C (Pingo.merge C L T H) L' = known C (Pingo.merge C L T H') L' := by
  funext pid b k j m; simp only [Game.known, h.bitsAt]
theorem pointAt (L' : Layout Γ) (x : Item Γ) : x.pointAt (Pingo.merge C L T H) L' = x.pointAt (Pingo.merge C L T H') L' := by
  funext j; simp only [Item.pointAt, Item.check, h.masksAt, h.foldsAt]
theorem delta (L' : Layout Γ) (x : Item Γ) : x.delta (Pingo.merge C L T H) L' = x.delta (Pingo.merge C L T H') L' := by
  simp only [Item.delta, Item.check, Item.values, h.masksAt, h.foldsAt]
theorem coins (E a b a' b') (pid : Dig) (L' : Layout Γ) : Ideal.coins ⟨Pingo.merge C L T H, E, a, b⟩ pid L' =
    Ideal.coins ⟨Pingo.merge C L T H', E, a', b'⟩ pid L' := by
  funext b k; simp only [Ideal.coins, h.merge (c := .bit ..) id]
end Alike
end Pingo.Game.Locks
