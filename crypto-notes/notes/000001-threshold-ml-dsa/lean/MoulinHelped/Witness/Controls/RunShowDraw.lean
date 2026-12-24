import MoulinHelped.Proof.Findings.AuditRun
import MoulinHelped.Witness.Controls.GameDraw
import MoulinHelped.Witness.Controls.RunShowEnd
open Shared.Gauss Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem avg_swap' {β γ : Type} (p : PMF β) (q : PMF γ) (F : β → γ → ℝ≥0∞) :
    avg p (fun b => avg q (F b)) = avg q fun c => avg p fun b => F b c := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..

theorem avg_at {ι β : Type} [Fintype ι] (fb : Fintype β) (nb : Nonempty β) (fx : Fintype (ι → β))
    (nx : Nonempty (ι → β)) (i : ι) (ψ : β → ℝ≥0∞) :
    avg (@unif (ι → β) fx nx) (fun x => ψ (x i)) = avg (@unif β fb nb) ψ := by
  rw [Find.unif_inst fx Pi.instFintype nx nx]
  rw [← Tool.Hyb.avg_update i (fun x => ψ (x i))]
  simp only [Function.update_self, Tool.Hyb.avg_const]

theorem nth_zero' (f : Fin (2 ^ 21) → Twin) : nth f 0 = f ⟨0, by norm_num⟩ := by
  unfold nth; rw [dif_pos (by norm_num)]

theorem pad_eq (π : Table G3) : (padOver s1' univ (fun j => (π s1' j, π j s1')) .online 0).1 =
    (π s1' s2 .online ⟨0, by norm_num⟩).1 - (π s0 s1' .online ⟨0, by norm_num⟩).1 := by
  rw [pad_guess π]; simp only [guess, nth_zero']

theorem s0_ne : s0 ≠ s1' := by decide

theorem pad_hit (y g : Fp) : avg (unif (Table G3))
    (fun π => if y + (padOver s1' univ (fun j => (π s1' j, π j s1')) .online 0).1 = g then (1 : ℝ≥0∞) else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  have inner (c : Fp) : avg (unif (Party G3 → PairStreams))
      (fun b => if y + ((b s2 .online ⟨0, by norm_num⟩).1 - c) = g then (1 : ℝ≥0∞) else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
    refine (avg_at inferInstance inferInstance _ _ s2 (fun a : PairStreams => if y + ((a .online ⟨0, by norm_num⟩).1 - c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
    refine (avg_at inferInstance inferInstance _ _ Use.online
      (fun f : Fin (2 ^ 21) → Twin => if y + ((f ⟨0, by norm_num⟩).1 - c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
    refine (avg_at inferInstance inferInstance _ _ (⟨0, by norm_num⟩ : Fin (2 ^ 21))
      (fun t : Twin => if y + (t.1 - c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
    refine (Up.Alg.avg_unif_onto (AddMonoidHom.fst Fp _ : Twin →+ Fp) Prod.fst_surjective
      (fun u : Fp => if y + (u - c) = g then (1 : ℝ≥0∞) else 0)).trans ?_
    have h (b : Fp) : (y + (b - c) = g) ↔ (1 * b + (y - c) = g) := by constructor <;> intro h <;> linear_combination h
    simp only [h]; exact guess_once 1 (y - c) g one_ne_zero
  simp only [pad_eq]
  rw [Find.unif_inst _ Pi.instFintype inferInstance inferInstance, ← Tool.Hyb.avg_update s1']
  simp only [Function.update_self, Function.update_of_ne s0_ne]
  rw [avg_swap']
  exact (congrArg _ (funext fun x => inner _)).trans (Tool.Hyb.avg_const _ _)
end MoulinHelped.Ablation.Game
