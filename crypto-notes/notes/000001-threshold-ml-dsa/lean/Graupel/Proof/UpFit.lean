import Graupel.Proof.FloodLock
import Graupel.Statement.Reductions.Ciphertexts
open Common
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function
open Graupel.Proof.Sign (Engine)
open Graupel.Proof.Flood (Lane added)
variable {r cap : ℝ}

theorem one_value {x : ZQ} (h : Within (fun _ : Fin 1 => x) (fun _ => r) cap) (c : 0 ≤ cap) :
    ∃ e, |e| ≤ cap ∧ EqModOne x (r + e) := by
  obtain ⟨y, hy, a⟩ := h
  exact ⟨y 0, abs_le_of_sq_le_sq (by simpa using hy) c, a 0⟩
theorem room : 0 ≤ (2 : ℝ) ^ (-101.99 : ℝ) - 1 / realQ := by
  have := Flood.le_two (x := -101.99) (-102) 1 100 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : 1 / realQ ≤ 2 ^ (-102 : ℤ) * 1 := by norm_num [realQ]
  linarith
def rows {β : Type} (v : Vec 4 β) : Lane β := fun c i => v (finProdFinEquiv (c, i))
theorem rows_sq (v : Vec 4 ℝ) : (rows v).sq = ∑ i, v i ^ 2 :=
  (Fintype.sum_prod_type' fun c i => rows v c i ^ 2).symm.trans (finProdFinEquiv.sum_comp fun i => v i ^ 2)
theorem places_mono {a b : ℕ} (h : a ≤ b) : lockPlaces a ≤ lockPlaces b := by
  unfold lockPlaces; refine Nat.mul_le_mul h ?_; split_ifs <;> omega
end Graupel.Proof.Up.Sums
