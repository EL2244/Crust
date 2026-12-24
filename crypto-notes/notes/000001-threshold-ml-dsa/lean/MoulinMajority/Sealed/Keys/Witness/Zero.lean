import MoulinMajority.Sealed.Keys.Layer
import MoulinMajority.Witness.Bytes.RunTableWide
/-! # Streams that give wide integers and dithers 0 -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Shared.Games Moulin.Proof Moulin.Sampler
open MoulinMajority.OnBytes.Witness (tbWide tw_gauss)
open Moulin.Engine (nth)
variable {G : Setup}

theorem draw_zero {s : ℕ → Stream} (h : ∀ l < 4, s l = tbWide) {d : ℕ × ℕ} {n : ℕ} (hd : (weights d.1 d.2).length ≤ 2 ^ 10) (hn : n < 2 ^ 11) : drawGa s d n = 0 := by
  simp only [drawGa]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have := (List.mem_zipIdx hx).2.1
  have : n / 4 * (weights d.1 d.2).length ≤ 2 ^ 9 * 2 ^ 10 := Nat.mul_le_mul (by omega) hd
  rw [h _ (Nat.mod_lt n (by norm_num)), tw_gauss _ (by omega), mul_zero]
theorem wideOf_zero : wideOf (fun _ => tbWide) = 0 := by
  funext k
  have (n : Fin 1301) : drawGa (nth fun _ : Fin 4 => tbWide) (13, 0) n = 0 :=
    draw_zero (fun _ h => dif_pos h) (by simp [weights]) (by omega)
  simp only [wideOf, this]
  unfold nth; split_ifs <;> exact Int.cast_zero
theorem wide_zero : ∃ s, wideOf s = 0 := ⟨_, wideOf_zero⟩
theorem narrow_short (f : ℕ) (d : ℕ × ℕ) : (weights (narrowChain f d).1 (narrowChain f d).2).length ≤ 2 ^ 10 := by
  have (l : List ℕ) (h : ∀ x ∈ l, x ≤ 20) : l.getLastD 0 ≤ 20 := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
    · exact Nat.zero_le _
    · simpa using h x (by simp)
  have : (narrowChain f d).1 ≤ 20 := this _ fun x m => by have := List.mem_range'_1.1 (List.mem_filter.1 m).1; omega
  unfold weights; split_ifs <;> simp <;> omega
theorem ditherAt_zero (i : Party G) : ditherAt i (fun _ => tbWide) = 0 :=
  Prod.ext (funext fun k => draw_zero (fun l h => dif_pos (show l < 8 by omega)) (narrow_short ..) (by omega))
    (funext fun k => draw_zero (fun l h => dif_pos (show 4 + l < 8 by omega)) (narrow_short ..) (by omega))
end MoulinMajority.Sealed.Keys
