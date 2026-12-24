import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Signer.Whole.AlgField
import MoulinHelped.Witness.Controls.GameFits
open Shared.Gauss Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem avg_pure_m {α : Type} (x : α) (φ : α → ℝ≥0∞) : avg (pure x : PMF α) φ = φ x := avg_pure x φ
theorem cell_apply (b : Bool) (n : ℕ) (v : Bool → ℕ → Fp) : cell b n v = v b n := rfl

def first0 : Fresh →+ Fp where
  toFun x := x true ⟨0, by norm_num⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem guess_once (c d z : Fp) (hc : c ≠ 0) :
    avg (unif Fp) (fun b => if c * b + d = z then 1 else 0) = (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  rw [Up.Alg.avg_unif_eq]
  have h (b : Fp) : (c * b + d = z) ↔ b = c⁻¹ * (z - d) := by
    constructor
    · intro h; rw [← h]; field_simp; ring
    · intro h; rw [h]; field_simp; ring
  simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

theorem redraw_hit (w : World G4) (a : PrepRun G4) (κ : PrepResult G4) (ha : a.transcript.task = t4) (h3 : 3 ≤ a.transcript.past.length)
    (c d z : Fp) (hc : c ≠ 0) :
    avg (w.redraw ρ0 a κ) (fun aim => if c * (aim .keyMask 0).1 + d = z then 1 else 0) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  have hnew : a.transcript.task.receivers = ∅ := by rw [ha]; rfl
  have htr : (ρ0 a.transcript.task).trace a.transcript = some (⟨fun _ => none, fun x k => if x = .keyMask ∧ k = 0 then cell true 0 else 0⟩, [],
      a.transcript.past.reverse.drop 3) := by
    simp [ρ0, Plan.trace, h3, P0, walk]
  have hmem : i4 ∈ a.transcript.task.parties \ G4.corrupt := by
    rw [ha]; refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · show i4 ∈ G4.members 0; rw [G4_on_zero]; exact mem_univ _
    · decide
  have hmin : (a.transcript.task.holders \ G4.corrupt).min = some i4 := by
    rw [show a.transcript.task.holders = a.transcript.task.parties by rw [ha]; rfl]
    exact le_antisymm (Finset.min_le hmem) (Finset.le_min fun b _ => WithTop.coe_le_coe.2 (Fin.le_iff_val_le_val.2 (Nat.zero_le _)))
  have hk : a.transcript.task.slots = 0 := by rw [ha]; rfl
  simp only [World.redraw, hk, hnew, ne_eq, not_true_eq_false, if_false, htr, hmin]
  simp only [bind, Tool.Hyb.avg_bind']
  have hfree (x : Fresh) : World.merge ρ0 w a.transcript x true 0 = first0 x := by
    have hf : (ρ0 a.transcript.task).Free a.transcript true 0 := by
      simp [Plan.Free, ρ0, P0, ha, t4, Task.attempts]
    simp [World.merge, hf, first0, nth]
  simp only [avg_pure_m, and_self, if_true, cell_apply, hfree, Tool.Hyb.avg_const]
  have hgiven : (given (unif Fresh) fun x => Met (World.merge ρ0 w a.transcript x) []) = unif Fresh := by
    have hm : ∀ x, Met (World.merge ρ0 w a.transcript x) [] := fun x y hy => by simp at hy
    simp only [given]
    split_ifs with h
    · ext x
      rw [PMF.filter_apply]
      have hs : {x : Fresh | Met (World.merge ρ0 w a.transcript x) []} = Set.univ := Set.eq_univ_of_forall hm
      simp only [hs, Set.indicator_univ, PMF.tsum_coe, inv_one, mul_one]
    · rfl
  rw [hgiven, Up.Alg.avg_unif_onto first0 (fun b => ⟨fun _ _ => b, rfl⟩) (fun b => if c * b + d = z then 1 else 0),
    guess_once c d z hc]
end MoulinHelped.Ablation.Game
