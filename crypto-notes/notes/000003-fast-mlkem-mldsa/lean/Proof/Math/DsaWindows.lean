import Proof.Twin.DsaBounds
import Spec.Real
import Proof.Twin.Fips202
import Proof.Math.DsaNtt
import Proof.Math.DsaRound
/-! # Sums of windows are products with the challenge -/
namespace PQ.Math.Dsa
open PQ.Spec.Dsa Finset

/-- The string −s, s, −s. -/
def spread (s : Poly) (t : Nat) : Int := if t < 256 then -s.at t else if t < 512 then s.at (t - 256) else -s.at (t - 512)

/-- The sum of the windows at the offsets. -/
def windowSum (os : List Nat) (s : Poly) : Poly := poly fun k => (os.map fun o => spread s (o + k)).sum

theorem times_term (s : Poly) {o k : Nat} (h1 : 1 ≤ o) (h2 : o ≤ 512) (hk : k < 256) :
    times (termAt o) s.at k = spread s (o + k) := by
  rw [times]
  by_cases c : o ≤ 256
  · rw [sum_eq_single (256 - o) (fun j hj ne => by
      have := mem_range.1 hj; rw [termAt, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]) (by simp; omega),
      termAt, ite_eq_left (by omega), one_mul, shift, spread]
    by_cases e : 256 - o ≤ k
    · rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_left (by omega), show k - (256 - o) = o + k - 256 by omega]
    · rw [ite_eq_right e, ite_eq_left (by omega), show k + 256 - (256 - o) = o + k by omega]
  · rw [sum_eq_single (512 - o) (fun j hj ne => by
      have := mem_range.1 hj; rw [termAt, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]) (by simp; omega),
      termAt, ite_eq_right (by omega), ite_eq_left (by omega), shift, spread, ite_eq_right (c := o + k < 256) (by omega)]
    by_cases e : 512 - o ≤ k
    · rw [ite_eq_left e, ite_eq_right (by omega), neg_one_mul, show k - (512 - o) = o + k - 512 by omega]
    · rw [ite_eq_right e, ite_eq_left (by omega), neg_one_mul, neg_neg, show k + 256 - (512 - o) = o + k - 256 by omega]

theorem times_offsets (s : Poly) {k : Nat} (hk : k < 256) : ∀ os : List Nat, (∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) →
    times (fun j => (os.map (termAt · j)).sum) s.at k = (os.map fun o => spread s (o + k)).sum
  | [], _ => by simp [times]
  | o :: os, h => by
    have a := h o (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, ← times_term s a.1 a.2 hk, ← times_offsets s hk os fun o ho => h o (List.mem_cons_of_mem _ ho)]
    simp only [times, List.map_cons, List.sum_cons, add_mul, sum_add_distrib]

/-- ⟨⟨c s⟩⟩ of Algorithm 7 is the sum of windows modulo q. -/
theorem product_windows {os : List Nat} (h : ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) (s : Poly) {k : Nat} (hk : k < 256) :
    (nttInv (multiplyNTT (ntt (ofOffsets os)) (ntt s))).at k % (q : Nat) = (windowSum os s).at k % (q : Nat) := by
  have : times (ofOffsets os).at s.at k = times (fun j => (os.map (termAt · j)).sum) s.at k := by
    unfold times
    refine sum_congr rfl fun j hj => ?_
    rw [ofOffsets, at_poly _ (mem_range.1 hj)]
  rw [product _ _ hk, this, windowSum, at_poly _ hk, times_offsets s hk os h]

theorem spread_le {s : Poly} {n t : Nat} (h : Below (n + 1) s) (ht : t < 768) : (spread s t).natAbs ≤ n := by
  unfold spread; split
  · have := h t (by omega); omega
  · split
    · have := h (t - 256) (by omega); omega
    · have := h (t - 512) (by omega); omega

theorem windowSum_le {s : Poly} {n k : Nat} (h : Below (n + 1) s) (hk : k < 256) : ∀ os : List Nat, (∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) →
    ((windowSum os s).at k).natAbs ≤ os.length * n := by
  intro os ho
  rw [windowSum, at_poly _ hk]
  induction os with
  | nil => simp
  | cons o os ih =>
    have a := spread_le h (t := o + k) (by have := ho o (List.mem_cons_self ..); omega)
    have b := ih fun o h => ho o (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

end PQ.Math.Dsa
