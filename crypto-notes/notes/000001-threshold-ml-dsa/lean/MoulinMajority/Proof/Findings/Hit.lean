import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.SizeForms
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem avg_mono_supp {β : Type} (p : PMF β) {f g : β → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : avg p f ≤ avg p g := by
  unfold avg
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 ha, zero_mul, zero_mul]

theorem val_le_one_supp {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) :
    ∀ (A : Prog Q R α) (s : σ), (∀ r ∈ (lawWith h A s).support, fin r.1 r.2 ≤ 1) → Hop.val h fin A s ≤ 1 := by
  intro A
  induction A with
  | ret a => intro s hf; rw [Tool.Hyb.val_ret]; exact hf (a, s) (by simp [lawWith])
  | draw p k ih =>
    intro s hf
    rw [Tool.Hyb.val_draw]
    refine (avg_mono_supp p (g := fun _ => 1) fun b hb => ih b s fun r hr => hf r ?_).trans (Tool.Hyb.avg_const p 1).le
    simp only [lawWith, PMF.mem_support_bind_iff]
    exact ⟨b, hb, hr⟩
  | ask x k ih =>
    intro s hf
    rw [Tool.Hyb.val_ask]
    refine (avg_mono_supp _ (g := fun _ => 1) fun r hr => ih r.1 r.2 fun r' hr' => hf r' ?_).trans
      (Tool.Hyb.avg_const _ 1).le
    simp only [lawWith, PMF.mem_support_bind_iff]
    exact ⟨r, hr, hr'⟩

def batchRid (t : Task G) (c : Party G → ℕ) : SessionId G :=
  (t, fun j => if j ∈ t.parties ∪ t.receivers then some (if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) else none, ({} : Broadcast G).sid)

end MoulinMajority.Find
