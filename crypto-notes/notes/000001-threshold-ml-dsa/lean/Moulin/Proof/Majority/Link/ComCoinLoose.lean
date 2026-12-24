import Common.Tools.Prog
import Moulin.Proof.Engine.BaseEachLaw
import Moulin.Proof.Majority.Link.ComCoinWrap
import MoulinUnaided.Proof.Whole.Channels.ComPlantSwap
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Maj.Com
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (each)
open _root_.Common (avg Leaves)
open Common.Hop (val)
open MoulinUnaided.Whole.LatticeCommit (swaps)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_bind' val_sample val_le_one)
variable {α β τ Q : Type} {R : Q → Type}

def Within (c : ℝ≥0∞) (μ ν : PMF β) : Prop := ∀ g : β → ℝ≥0∞, (∀ b, g b ≤ 1) → mean μ g ≤ mean ν g + c
theorem each_flat [Fintype β] [Nonempty β] (n : ℕ) : (each n fun _ => unif β) = unif (Fin n → β) :=
  PMF.ext fun v => by simp [Base.each_apply, ENNReal.inv_pow]
def oneReal (K : ComKey) : PMF Pledge := (unif (Piece × Bits)).map fun y => (y.1, com K (digits y.1.val) y.2, y.2)
def oneLoose (K : ComKey) : PMF Pledge := (unif Value).bind fun u => (late K u).map fun y => (y.1, u, y.2)
theorem one_two (K : ComKey) :
    Within (.ofReal (gap K)) (oneReal K) (oneLoose K) ∧ Within (.ofReal (gap K)) (oneLoose K) (oneReal K) := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩ <;> simp only [oneReal, oneLoose, late, mean_map, mean_bind, mean_flat_prod] <;>
    rw [mean_comm (unif Value), ← mean_const (unif Piece) (ENNReal.ofReal (gap K)), ← mean_add] <;>
    refine mean_mono _ fun x _ => ?_
  exacts [(swaps K _ (fun u r => g (x, u, r)) fun _ _ => hg _).1, (swaps K _ (fun u r => g (x, u, r)) fun _ _ => hg _).2]

theorem val_le_add (h : (x : Q) → τ → PMF (R x × τ)) {P : β → Prop} {p : Prog Q R β} (hp : Leaves P p) {f g : β → τ → ℝ≥0∞}
    {c : ℝ≥0∞} (hf : ∀ b t, P b → f b t ≤ g b t + c) (t : τ) : val h f p t ≤ val h g p t + c := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]; exact hf a t hp
  | draw q k ih => rw [val_draw, val_draw, ← avg_const q c, ← avg_add]; exact avg_mono _ fun b => ih b (hp b) t
  | ask x k ih => rw [val_ask, val_ask, ← avg_const (h x t) c, ← avg_add]; exact avg_mono _ fun r => ih r.1 (hp r.1) r.2
end Moulin.Engine.Maj.Com
