import Refine.Seed.Proof.SessionTop.Small
import Refine.Seed.Proof.SessionTop.Ext
import Refine.Seed.Proof.SessionTop.Machine
import Refine.Seed.Proof.SessionTop.Bounds
import Refine.Seed.Proof.SessionTop.Tied

/-! # The session's bounds on the code's game -/

namespace Refine.Seed.SessionTop.Proof

open Refine.Seed.SessionTop Classical Common

theorem on_code : OnCode := by
  intro Pr α _ st G ok real 𝒜 q c D hc
  have R := tied Pr α st G ok real 𝒜 q c D hc
  set rep := fun (y : CDraws st G) cs c => (worldOf y cs).reply real c
  have play : ∀ E : α → (y : CDraws st G) → World y → Prop,
      cPlay real 𝒜 E = (_root_.Seed.Tree.prob rep 𝒜 fun a y cs => E a y (worldOf y cs)).toReal := fun E =>
    _root_.Seed.Tree.chance_list _ _ _
  rw [play] at R ⊢
  refine le_trans (ENNReal.toReal_mono (_root_.Seed.Tree.prob_ne_top _ _ _) (_root_.Seed.Tree.prob_mono _ _ fun a y cs h => ?_)) R
  by_contra n
  push_neg at n
  obtain ⟨π, h1, r, h2, h3⟩ := h
  exact h3 ((code_is_machine Pr st G ok y cs n.2).2.1 n.1 π h1 r h2)

theorem claim : Claim := ⟨ext_exists, code_is_machine, carries, rare_bound, tied, on_code, costs, bounds, small⟩

end Refine.Seed.SessionTop.Proof
