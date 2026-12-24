import Moulin.Proof.Signer.Whole.AlgRingMul
import Moulin.Proof.Signer.Whole.Lines
open Common
noncomputable section
namespace Moulin.Proof.Up.Alg
open Classical Finset Shared.Games
open Shared.Gauss (Chal times conj)

theorem sum_along (c : Chal) (f : Fin 256 → Fp) : ∑ k, along c k * ntt f k = ∑ i, (c i : Fp) * f i := by
  have e (k : Fin 256) : along c k = ∑ i, (c i : Fp) * ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * k.val + 1) * i.val)) := by
    simp only [along, ntt, smul_eq_mul, pow_mul _ (2 * _ + 1), slot_rev, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [e, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← congrFun (intt_ntt f) i]
  simp only [intt, smul_eq_mul, mul_sum, mul_assoc]
theorem slots_add (a b : Fp) (x y y' : Both Fp) : slots a b x (y + y') = slots a b x y + slots a b x y' := by
  funext k
  have e {n : ℕ} (v w : Vec n Fp) (j : Fin n) : poly (v + w) j = poly v j + poly w j := rfl
  simp only [slots_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, e, ntt_add, mul_add, sum_add_distrib]
  ring
theorem sum_low (f : Fin 256 → ℤ) :
    ∑ i : Fin 128, (if i.val = 0 then 1 else 2) * f (i.castLE (by decide)) = f 0 + 2 * sides f := by
  have e : sides f = ∑ i : Fin 127, f (i.succ.castLE (by decide)) := by
    refine (sum_bij (fun i _ => i.succ.castLE (by decide)) (fun i _ => ?_) (fun i _ j _ h => ?_) (fun k hk => ?_)
      fun _ _ => rfl).symm
    · have := i.2
      simp only [mem_filter, mem_univ, true_and, Fin.val_castLE, Fin.val_succ]
      omega
    · exact Fin.succ_injective _ (Fin.castLE_injective _ h)
    · have := (mem_filter.1 hk).2
      exact ⟨⟨k.val - 1, by omega⟩, mem_univ _, Fin.ext (by simp only [Fin.val_castLE, Fin.val_succ]; omega)⟩
  rw [e, Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, if_true, one_mul, Fin.val_succ, Nat.succ_ne_zero, if_false]
  rfl
theorem sum_onGram (r : Row) (c : Chal) (s : Pair) :
    ∑ i, onGram c i * (gram r s (i.castLE (by decide)) : ℤ) =
      -12 * ((times c (conj c) 0 * gram r s 0 + 2 * sides fun i => times c (conj c) i * gram r s i : ℤ) : Fp) := by
  rw [← sum_low fun i => times c (conj c) i * gram r s i, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [onGram]
  push_cast
  ring
theorem sum_cross (r : Row) (c : Chal) (x s : Pair) {m d : Both Fp} (h : m + d = modP s) :
    ∑ k, along c k * slots r.sc1 r.sc2 (modP x) m k + ∑ k, along c k * slots r.sc1 r.sc2 (modP x) d k =
      ((∑ i, c i * cross r x s i : ℤ) : Fp) := by
  have := pairs r.sc1 r.sc2 x s
  rw [Int.cast_natCast, Int.cast_natCast, ← h, slots_add] at this
  simp only [Int.cast_sum, Int.cast_mul, cross]
  rw [← sum_along, ← this]
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
end Moulin.Proof.Up.Alg
