import Gyre.Party.Many.Proof.DeliverDefs
/-! # The phases of a member on bytes read no coins of signatures -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Party.Bridge (Width wd su)
open Gyre.Party.Drawn (Wallet)
export Gyre.Party.Bridge (Halts handle_shape handle_past handle_batch handle_vote handle_halts answer_same)
variable [Width] {H : Bytes → Out} {E : Rho → Mat} {x : Member}

/-- The phases read no coins of signatures. -/
theorem Phased.coins {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : Records.Typed.In p (primitives p κ K)) → x.Out} {gp v c a} {w w' : Wallet p} {t R} (R')
    (h : Phased gt H E (ora κ gt gp v c a w R) x w' t) : Phased gt H E (ora κ gt gp v c a w R') x w' t := by
  unfold Phased at h ⊢
  split <;> simp only [*] at h <;> exact h
end Gyre.Party.Many
