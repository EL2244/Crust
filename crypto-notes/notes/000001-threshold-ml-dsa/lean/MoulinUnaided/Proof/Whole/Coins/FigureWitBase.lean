import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.WholeCalls
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
noncomputable section
namespace Moulin.Proof.Joint
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (After Face Mid Mode Rules World M Reader learning simulator)
open Common (Layer Closed odds)
open Common.Hop (lower)
open Shared.Gauss.Core (leaves_any support_fixed)
open Quantum (Same)
open MoulinUnaided.Whole.Parts.Layouts (Cnt asks cnt_plant cnt_string)
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (e : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via e) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_any _ fun r => ih r (h r)
end
variable {E : Engine.Setup} {F : Face E} {α β ι : Type}
theorem around_kept (K : After F α) {p : Mid F β} (h : Cnt asks p 0) (w) : Leaves (·.2 = w) ((ofCoins p).serve K.around w) := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact fun i => ih i (h i (PMF.mem_support_uniformOfFintype i))
  | ask x k ih =>
    cases x with
    | draw e l => exact fun z => ih z (h.2 z)
    | _ => exact absurd h.1 (Nat.not_succ_le_zero 0)
theorem learning_zero {d N k m : ℕ} {D} (h : ∀ x, Leaves (· = false) (D x)) : learning d N k m D = 0 := by
  have z {β : Type} (p : Closed β) (k : β → Closed Bool) (h : ∀ x, Leaves (· = false) (k x)) : odds (p >>= k) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.apply_eq_zero_iff ..).2 fun m =>
      nomatch support_fixed (E := (· = false)) _ (leaves_any _ h) _ m))
  simp only [learning, z _ _ h, sub_self, abs_zero]
end Moulin.Proof.Joint
