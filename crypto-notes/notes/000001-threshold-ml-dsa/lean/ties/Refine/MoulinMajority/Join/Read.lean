import Common.Hops.Proof.On
import Refine.MoulinMajority.Join.Top
import Refine.MoulinMajority.Statement.Read
open MoulinMajority
/-! # Each stored share reads -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common

open Common.Hop in
theorem never (G : Setup) (k : Kit G) {α : Type} (B : ByteAdversary G α) : (onBytes k fun (_ : α) _ => pure false).chance B = 0 := by
  rw [Common.Hop.chance_eq]
  have l : ∀ a s, Common.Hop.raise ((onBytes k fun (_ : α) _ => pure false).last a s) = pure false := fun _ _ => rfl
  have e : (onBytes k fun (_ : α) _ => pure false).play B = (fun _ => false) <$> Common.Hop.play
      (Common.Hop.raise ((onBytes k fun (_ : α) _ => pure false).first ()))
      (fun x s => Common.Hop.raise ((onBytes k fun (_ : α) _ => pure false).host x s)) (fun _ _ => pure ()) B := by
    rw [← Common.Hop.play_map]; unfold Game.play; simp only [l]; rfl
  rw [e, lazy_map, show (fun _ : Unit => false) = Function.const Unit false from rfl, PMF.map_const]
  simp
theorem allRead_of (h : PartyClaim) : AllRead := fun bits G k ok laid sized =>
  ⟨fun α r A M hR hM => le_antisymm ((carried_of_keeps (last := fun (_ : α) _ => pure false) (fun _ _ => .ret _)
      (keeps_of_party h bits ok laid sized fun X _ _ _ w _ _ _ T ⟨x, hx, no⟩ => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
        obtain ⟨y, v, -, -, m⟩ := T.at hi
        exact absurd ⟨_, _, T.reading m⟩ no) r A M hR hM).trans_eq (never G k _)) ENNReal.toReal_nonneg,
    fun _ _ _ _ ⟨_, _, r, _⟩ => r.shared.2.2.2.2.symm⟩
end Refine.Moulin
