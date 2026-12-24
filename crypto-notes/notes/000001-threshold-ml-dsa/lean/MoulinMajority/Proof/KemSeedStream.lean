import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Bytes.Encoding
open Moulin.Engine
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common
open scoped ENNReal

def patch (pos n : ℕ) (u : Stream) (c : Fin n → Fin 256) : Stream := fun i =>
  if h : pos ≤ i.val ∧ i.val < pos + n then c ⟨i.val - pos, by omega⟩ else u i
def piece (pos n : ℕ) (u : Stream) : Fin n → Fin 256 := fun j => nth u (pos + j.val)

theorem piece_patch {pos n : ℕ} (h : pos + n ≤ 2 ^ 25) (u : Stream) (c : Fin n → Fin 256) : piece pos n (patch pos n u c) = c := by
  funext j
  have hj : pos + j.val < 2 ^ 25 := by omega
  simp only [piece, nth, hj, dif_pos, patch]
  rw [dif_pos (by constructor <;> simp)]
  congr 1; ext; simp

theorem patch_patch {pos n : ℕ} (h : pos + n ≤ 2 ^ 25) (u : Stream) (c : Fin n → Fin 256) :
    patch pos n (patch pos n u c) (piece pos n u) = u := by
  funext i
  simp only [patch]
  by_cases hi : pos ≤ i.val ∧ i.val < pos + n
  · rw [dif_pos hi]
    have : pos + (i.val - pos) < 2 ^ 25 := by omega
    simp only [piece, nth, this, dif_pos]
    congr 1; ext; simp; omega
  · rw [dif_neg hi, dif_neg hi]

theorem avg_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (f : α → ℝ≥0∞) :
    avg (unif α) (fun a => f (e a)) = avg (unif α) f := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply]
  exact e.sum_comp fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * f a

end MoulinMajority.KemSeed
