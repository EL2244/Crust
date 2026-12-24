import Rime.Estimates.Repair.Proof.ToolLastHyb
import Rime.Estimates.Repair.Proof.ToolLastSlipZero
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting Rime.Estimates.Repair.Last
open scoped ENNReal

theorem outlasts : Outlasts := by
  intro K L D a b B
  rw [chance_lasting true B, chance_lasting false B]
  simp only [Bool.not_true, Bool.not_false]
  have fin (h : (x : Lasting K L D) → St K L D → PMF (x.Reply × St K L D)) (g : Bool → St K L D → Bool) :
      val h (fun r t => indB (g r t)) (B ()) (init K) ≠ ⊤ := val_ne_top h g (B ()) (init K)
  have t := truth_le (a := a) (b := b) (B ())
  have s0 : val (world K a b (fun _ _ => false) true) (fun r t => indB (r && !t.2.2.1)) (B ()) (init K) =
      hyb (a := a) (b := b) 0 0 B := by rw [hyb, world_first]
  rw [s0] at t
  have t' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _, ENNReal.sum_ne_top.mpr fun v _ =>
    ENNReal.sum_ne_top.mpr fun j _ => fin _ _⟩) t
  rw [ENNReal.toReal_add (fin _ _) (ENNReal.sum_ne_top.mpr fun v _ => ENNReal.sum_ne_top.mpr fun j _ => fin _ _),
    ENNReal.toReal_sum fun v _ => ENNReal.sum_ne_top.mpr fun j _ => fin _ _] at t'
  simp only [ENNReal.toReal_sum fun j _ => fin _ _] at t'
  have h1 := hyb_all (a := a) (b := b) B a
  have h2 := ENNReal.toReal_mono (fin _ _) (last_le (a := a) (b := b) (B ()))
  have h3 : ∑ v ∈ Finset.range a, ∑ j ∈ Finset.range b,
      (val (world K a b (fun _ _ => false) false) (fun _ t => indB (decide ((v, j) ∈ t.2.2.2))) (B ()) (init K)).toReal ≤
      ∑ v ∈ Finset.range a, ∑ j ∈ Finset.range b, slip K ((toSlip K L D a b v j).run B) :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ =>
      ENNReal.toReal_le_of_le_ofReal (by unfold slip odds; exact ENNReal.toReal_nonneg) (slip_bound v j B)
  simp only [hyb] at h1 t'
  simp only [Finset.sum_add_distrib]
  linarith
end Rime.Estimates.Repair
