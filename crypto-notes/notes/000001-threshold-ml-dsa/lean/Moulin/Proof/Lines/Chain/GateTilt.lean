import Moulin.Proof.Lines.Chain.GateRing
open Common
noncomputable section
namespace Moulin.Proof.Lines.Test
open Finset Shared.Games
open Shared.Gauss (times conj)

def kappa (r : Row) : Fin (5 * 256) ⊕ Fin (6 * 256) → ℤ := Sum.elim (fun _ => 2 * (r.sc1 : ℤ)) fun _ => 2 * (r.sc2 : ℤ)
def cs (c : Fin 256 → ℤ) (s : Pair) : Fin (5 * 256) ⊕ Fin (6 * 256) → ℤ := Sum.elim (scale c s.1) (scale c s.2)
def flat (x : Pair) : Fin (5 * 256) ⊕ Fin (6 * 256) → ℤ := Sum.elim x.1 x.2

variable (r : Row)

theorem gram_anti (s : Pair) (m : Fin 256) (hm : m ≠ 0) : gram r s (-m) = -gram r s m := by
  simp only [gram, paired, auto_anti _ m hm, sum_neg_distrib]
  ring

theorem energy (c : Fin 256 → ℤ) (s : Pair) : ∑ k, (kappa r k * cs c s k) ^ 2 =
    4 * (times c (conj c) 0 * gram r s 0 + 2 * sides fun i => times c (conj c) i * gram r s i) := by
  rw [← fold _ _ (auto_anti c) (gram_anti r s), Fintype.sum_sum_type]
  simp only [kappa, cs, Sum.elim_inl, Sum.elim_inr, mul_pow, ← mul_sum]
  rw [sum_vec, sum_vec]
  simp only [scale_part, sq_times, gram, paired, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin 6)))]
  congr 1 <;> refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_ <;> ring

theorem crossed (c : Fin 256 → ℤ) (x s : Pair) : ∑ k, flat x k * (kappa r k * cs c s k) = 2 * ∑ i, c i * cross r x s i := by
  have one {n : ℕ} (a : ℤ) (u v : Vec n ℤ) : ∑ k, u k * (2 * a * scale c v k) =
      2 * ∑ i, c i * (a * ∑ j, times (part u j) (conj (part v j)) i) := by
    have e (j : Fin n) : ∑ k, u (finProdFinEquiv (j, k)) * (2 * a * times c (part v j) k) =
        2 * a * ∑ i, c i * times (part u j) (conj (part v j)) i := by
      rw [← dot_times, mul_sum]
      exact sum_congr rfl fun k _ => by rw [part]; ring
    rw [sum_vec]
    simp only [scale_part, e, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_sum_type]
  simp only [flat, kappa, cs, Sum.elim_inl, Sum.elim_inr, one, cross, paired, mul_add, sum_add_distrib]

theorem tilt_eq (x s : Pair) (c : Fin 256 → ℤ) :
    logRatio r x s c = -6 * ∑ k, flat x k * (kappa r k * cs c s k) - 3 * ∑ k, (kappa r k * cs c s k) ^ 2 := by
  rw [crossed, energy, logRatio]
  ring

end Moulin.Proof.Lines.Test
