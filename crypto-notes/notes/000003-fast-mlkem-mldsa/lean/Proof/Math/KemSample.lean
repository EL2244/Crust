import Proof.Twin.Fips203
import Spec.Real
import Proof.Twin.Fips202
/-! # SampleNTT gives the first 256 candidates below q -/
namespace PQ.Math.Kem
open Spec Spec.Kem
variable [Perm]

/-- Candidate `n` of the stream: twelve bits, two from three bytes. -/
def candidate (s : Nat → Byte) (n : Nat) : Nat :=
  let C := fun i => (s (3 * (n / 2) + i)).toNat
  if n % 2 = 0 then C 0 + 256 * (C 1 % 16) else C 1 / 16 + 16 * C 2

/-- The candidates below q among the first `n`. -/
def accepted (s : Nat → Byte) (n : Nat) : Poly := (((List.range n).map (candidate s)).filter (· < q)).map (Fin.ofNat q)

omit [Perm] in
theorem accepted_succ (s : Nat → Byte) (n : Nat) :
    accepted s (n + 1) = accepted s n ++ if candidate s n < q then [Fin.ofNat q (candidate s n)] else [] := by
  simp only [accepted, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons]
  by_cases h : candidate s n < q <;> simp [h]

omit [Perm] in
theorem accepted_prefix (s : Nat → Byte) (n m : Nat) : ∃ r, accepted s (n + m) = accepted s n ++ r := by
  induction m with
  | zero => exact ⟨[], by simp⟩
  | succ m ih => obtain ⟨r, e⟩ := ih; exact ⟨_, by rw [← Nat.add_assoc, accepted_succ, e, List.append_assoc]⟩

omit [Perm] in
theorem step_eq (s : Nat → Byte) (t : Nat) (h : (accepted s (2 * t)).length < 256) :
    sampleStep s t (accepted s (2 * t)) = (accepted s (2 * (t + 1))).take 256 := by
  have e0 : candidate s (2 * t) = (s (3 * t + 0)).toNat + 256 * ((s (3 * t + 1)).toNat % 16) := by
    simp [candidate]
  have e1 : candidate s (2 * t + 1) = (s (3 * t + 1)).toNat / 16 + 16 * (s (3 * t + 2)).toNat := by
    have : (2 * t + 1) / 2 = t := by omega
    simp [candidate, this]
  rw [Nat.mul_succ, accepted_succ, accepted_succ]
  simp only [sampleStep, ← e0, ← e1]
  generalize accepted s (2 * t) = a at *
  by_cases h0 : candidate s (2 * t) < q <;> by_cases h1 : candidate s (2 * t + 1) < q <;> simp only [h0, h1, ite_true, ite_false, true_and, false_and, List.append_nil]
  · split
    · rw [List.take_of_length_le (by simp at *; omega)]
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega)]
  · rw [ite_eq_left h, List.take_of_length_le (by simp; omega)]
  · rw [List.take_of_length_le (by omega)]

omit [Perm] in
theorem loop_of (s : Nat → Byte) (m t : Nat) (h : 256 ≤ (accepted s (2 * (t + m))).length) :
    SampleLoop s t ((accepted s (2 * t)).take 256) ((accepted s (2 * (t + m))).take 256) := by
  induction m generalizing t with
  | zero => exact .done (by simp at *; omega)
  | succ m ih =>
    by_cases c : (accepted s (2 * t)).length < 256
    · rw [List.take_of_length_le (Nat.le_of_lt c)]
      refine .turn c ?_
      rw [step_eq s t c, show t + (m + 1) = t + 1 + m by omega]
      exact ih _ (by rwa [show t + 1 + m = t + (m + 1) by omega])
    · obtain ⟨r, e⟩ := accepted_prefix s (2 * t) (2 * (m + 1))
      rw [Nat.mul_add, e, List.take_append_of_le_length (by omega)]
      exact .done (by simp; omega)

omit [Perm] in
theorem SampleLoop.unique {s t a x y} (h : SampleLoop s t a x) (k : SampleLoop s t a y) : x = y := by
  induction h with
  | done c => cases k with
    | done => rfl
    | turn d => exact absurd d c
  | turn c _ ih => cases k with
    | done d => exact absurd c d
    | turn _ k => exact ih k

omit [Perm] in
/-- If the first `n` candidates hold 256 below q, the first 256 of these are the result. -/
theorem sample_of {s : Nat → Byte} {n : Nat} (h : 256 ≤ (accepted s n).length) :
    SampleLoop s 0 [] ((accepted s n).take 256) := by
  obtain ⟨r, e⟩ := accepted_prefix s n n
  have := loop_of s n 0 (by rw [Nat.zero_add, Nat.two_mul, e]; simp; omega)
  rwa [Nat.zero_add, Nat.two_mul n, e, List.take_append_of_le_length h] at this

end PQ.Math.Kem
