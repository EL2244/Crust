import Model.Skel.Core
import Model.Skel.Literal
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

theorem openKey_reparam {α : Type} [DecidableEq α] {u : List α} (hn : u.Nodup) (f : α → α)
    (hf : ∀ a b, f a = f b → a = b) (g : α → Rat) :
    (unif u).E (fun κ => if f κ ∈ u then g (f κ) else 0)
      = (unif u).E (fun v => if v ∈ u.map f then g v else 0) := by
  rw [E_unif, E_unif]; congr 1
  have l : ∀ κ ∈ u, (if f κ ∈ u then g (f κ) else 0)
      = lsum u (fun v => if f κ = v then g v else 0) := fun κ _ => by
    split
    · rename_i h; exact (lsum_ite_eq hn h g).symm
    · rename_i h
      refine (lsum_zero u).symm.trans (lsum_congr (fun v hv => ?_))
      have : ¬ f κ = v := fun e => h (e ▸ hv)
      simp only [this, if_false]
  rw [lsum_congr l, lsum_comm]
  apply lsum_congr; intro v _
  split
  · rename_i h
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp h
    refine Eq.trans (lsum_congr (fun a _ => ?_)) (lsum_ite_eq hn hκ (fun _ => g (f κ)))
    have : (f a = f κ) ↔ (κ = a) := ⟨fun e => (hf _ _ e).symm, fun e => e ▸ rfl⟩
    simp only [this]
  · rename_i h
    refine Eq.trans (lsum_congr (fun a ha => ?_)) (lsum_zero u)
    have : ¬ f a = v := fun e => h (List.mem_map.mpr ⟨a, ha, e⟩)
    simp only [this, if_false]

end Skel
