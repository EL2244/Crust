import Frm.EvLatEx
namespace Frm.Ev
open Skel Lean.Grind
attribute [local instance] Ring.intCast
variable {Pb Pr HX HY ι : Type} {q t Δ : Nat} [NeZero q] [NeZero t]

omit [NeZero t] in
/-- A carry in the sum of two plaintexts adds q − t Δ to the error. -/
theorem scale_add (hq : t * Δ ≤ q) (μ ν : Fin t) :
    ∃ z : Int, z.natAbs ≤ q - t * Δ ∧ scale q Δ μ + scale q Δ ν = scale q Δ (μ + ν) + z := by
  have q0 : (((q : Nat) : Int) : Fin q) = 0 := by
    show (Fin.intCast (q : Int) : Fin q) = 0
    unfold Fin.intCast; rw [if_pos (Int.natCast_nonneg q)]; exact Fin.ext (Nat.mod_self q)
  unfold scale
  rw [Fin.val_add, ← Ring.intCast_add, ← Int.natCast_add, ← Nat.mul_add]
  by_cases c : μ.val + ν.val < t
  · exact ⟨0, Nat.zero_le _, by rw [Nat.mod_eq_of_lt c, ← Ring.intCast_add, Int.add_zero]⟩
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    refine ⟨-((q - t * Δ : Nat) : Int), by omega, ?_⟩
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (show d < t by omega), ← Ring.intCast_add, Nat.mul_add, Nat.mul_comm Δ t,
      show ((t * Δ + Δ * d : Nat) : Int) = ((Δ * d : Nat) + -((q - t * Δ : Nat) : Int)) + (q : Nat) by omega, Ring.intCast_add, q0,
      Semiring.add_zero]
theorem scale_sum (hq : t * Δ ≤ q) {η : Nat} (T : List ι) {x : ι → Fin q} {μ : ι → Fin t}
    (h : ∀ i, ∃ z : Int, z.natAbs ≤ η ∧ x i = scale q Δ (μ i) + z) :
    ∃ z : Int, z.natAbs ≤ T.length * (η + (q - t * Δ)) ∧ Lss.ksum T x = scale q Δ (Lss.ksum T μ) + z := by
  induction T with
  | nil => exact ⟨0, Nat.zero_le _, by
      show (0 : Fin q) = ((Δ * 0 : Nat) : Int) + ((0 : Int) : Fin q); rw [← Ring.intCast_add]; exact Ring.intCast_zero.symm⟩
  | cons i T ih =>
    obtain ⟨z, hz, e⟩ := ih
    obtain ⟨u, hu, e'⟩ := h i
    obtain ⟨c, hc, ec⟩ := scale_add hq (μ i) (Lss.ksum T μ)
    refine ⟨c + (u + z), by rw [List.length_cons, Nat.add_mul]; omega, ?_⟩
    show x i + Lss.ksum T x = scale q Δ (μ i + Lss.ksum T μ) + _
    rw [e, e', Ring.intCast_add, Ring.intCast_add, ← Semiring.add_assoc (scale q Δ (μ i + Lss.ksum T μ)), ← ec]
    generalize scale q Δ (μ i) = a, scale q Δ (Lss.ksum T μ) = b, (u : Fin q) = c, (z : Fin q) = d
    grind
theorem sub_sum {K : Type} [CommRing K] (T : List ι) (f g : ι → K) : Lss.ksum T f - Lss.ksum T g = Lss.ksum T fun i => f i - g i := by
  induction T with
  | nil => show (0 : K) - 0 = 0; grind
  | cons i T ih => show f i + Lss.ksum T f - (g i + Lss.ksum T g) = f i - g i + Lss.ksum T _; rw [← ih]; grind
/-- **Evaluated ciphertexts.** At the numbers of rows_numbers, a sum of up to 2^10 ciphertexts with errors up to 2^19 has an error
within the bound and decrypts to the sum of the plaintexts. -/
theorem rows_sum {l w gen} {pub : _ → Pb} {guard : Pb → _ × _ × Pr → HP HX HY Bool} {T : List ι} (hT : T.length ≤ 2 ^ 10)
    (A : ι → Fin (2 ^ 10) → Fin l → Fin (2 ^ 127 - 1)) (y : ι → Fin (2 ^ 10) → Fin (2 ^ 127 - 1)) (μ : ι → Fin (2 ^ 10) → Fin (2 ^ 15))
    {s o} (p : Pr) (h : ∀ i r, ∃ z : Int, z.natAbs ≤ 2 ^ 19 ∧
      y i r - inner (A i r) s = scale (2 ^ 127 - 1) (2 ^ 112 - 1) (μ i r) + (z : Fin (2 ^ 127 - 1))) :
    let N := (rows (2 ^ 127 - 1) (2 ^ 15) (2 ^ 112 - 1) l w (2 ^ 10) (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin (2 ^ 127 - 1))
    let c := (fun r j => Lss.ksum T (A · r j), fun r => Lss.ksum T (y · r), p)
    N.good (s, o) c ∧ N.val c (s, o) = fun r => Lss.ksum T (μ · r) := by
  have k (r) : ∃ z : Int, z.natAbs ≤ 2 ^ 30 ∧ Lss.ksum T (y · r) - inner (fun j => Lss.ksum T (A · r j)) s =
      scale (2 ^ 127 - 1) (2 ^ 112 - 1) (Lss.ksum T (μ · r)) + (z : Fin (2 ^ 127 - 1)) :=
    let ⟨z, a, e⟩ := scale_sum (by decide) T (h · r)
    ⟨z, Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_right _ hT) (by decide)), by rw [← e, ← sub_sum, ← inner_ksum]⟩
  refine ⟨rows_good (by decide) (by decide) fun r => ⟨_, k r⟩, funext fun r => ?_⟩
  obtain ⟨z, a, e⟩ := k r
  have n {K : Type} [CommRing K] (a b : K) : a + -1 * b = a - b := by grind
  exact (congrArg (round _ _) ((n _ _).trans e)).trans (round_scale (by decide) (by decide) _ a)

end Frm.Ev
