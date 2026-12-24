import Moulin.Proof.Majority.Link.ComCoinDefer
import Moulin.Proof.Majority.Roster.LoneChainLaw
open Common Moulin.Engine.Maj.Com
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg Leaves)
open Common.Hop (val)
open Common.Hop (leaves_bind leaves_map leaves_true avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono val_ret val_pure val_draw val_ask val_bind val_bind' val_sample val_le_one)
variable {α β τ ι X Q : Type} {R : Q → Type}

theorem val_dead {h : (x : Q) → τ → PMF (R x × τ)} {fin : β → τ → ℝ≥0∞} (Dead : τ → Prop)
    (step : ∀ x t, Dead t → ∀ r ∈ (h x t).support, Dead r.2) (last : ∀ a t, Dead t → fin a t = 0)
    (p : Prog Q R β) (t : τ) (ht : Dead t) : val h fin p t = 0 := by
  induction p generalizing t with
  | ret a => rw [val_ret, last a t ht]
  | draw p k ih => rw [val_draw]; exact (congrArg _ (funext fun b => ih b t ht)).trans (avg_const _ _)
  | ask x k ih => rw [val_ask]; exact (avg_congr fun r hr => ih r.1 r.2 (step x t ht r hr)).trans (avg_const _ _)
theorem call_le {h : (x : Q) → τ → PMF (R x × τ)} {x : Q} {t : τ} {f g : R x → τ → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ r ∈ (h x t).support, f r.1 r.2 ≤ g r.1 r.2 + c) :
    val h f (call x) t ≤ val h g (call x) t + c := by
  rw [val_call, val_call, ← avg_const (h x t) c, ← avg_add]
  exact avg_le_avg hf
end MoulinUnaided.Whole.KeyStore.Chain
