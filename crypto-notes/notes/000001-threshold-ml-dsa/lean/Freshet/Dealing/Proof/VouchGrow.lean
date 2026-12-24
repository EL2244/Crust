import Freshet.Dealing.Proof.VouchEuf
/-! # Honest steps only add vouches -/
noncomputable section
namespace Freshet.Dealing
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α : Type}

theorem leaves_pure' {Q : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h

theorem leaves_ite {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α}
    (hp : Leaves P p) (hq : Leaves P q) : Leaves P (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]; exact hp
  · rw [if_neg h]; exact hq

/-- What an honest step keeps: every vouch made before. -/
abbrev Grows (s s' : State G) : Prop := ∀ y ∈ s.vouched, y ∈ s'.vouched

theorem act_grows (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) :
    Leaves (fun r => Grows s r.2) (act s κ l a x) := by
  cases x <;> simp only [act] <;>
    (repeat' first
      | (refine leaves_pure' ?_; intro y hy; exact hy)
      | (refine leaves_pure' ?_; intro y hy; exact List.mem_cons_of_mem _ hy)
      | (refine leaves_pure' ?_; intro y hy; split <;> first | exact hy | exact List.mem_cons_of_mem _ hy)
      | apply leaves_ite
      | (apply RangeKeys.leaves_any; intro)
      | (apply RangeKeys.leaves_map; intro)
      | split)
end Freshet.Dealing
