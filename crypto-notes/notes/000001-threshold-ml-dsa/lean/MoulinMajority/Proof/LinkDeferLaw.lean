import MoulinMajority.Proof.ByteDraws
import MoulinMajority.Proof.ByteSpent
import MoulinMajority.Proof.LinkDeferBase
open Common Moulin
noncomputable section
namespace MoulinMajority.Linking.Defer
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Byte
open scoped ENNReal

theorem share {X : Type} [Fintype X] [Nonempty X] (A B : Finset X) (n : ℕ) (n0 : n ≠ 0) (h : #B = n * #A) :
    (unif X).toOuterMeasure A = (unif X).toOuterMeasure B / n := by
  have c (S : Finset X) : (unif X).toOuterMeasure S = #S / Fintype.card X := by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]; simp
  rw [c, c, h, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm (n : ℝ≥0∞), mul_assoc, mul_assoc,
    mul_left_comm (n : ℝ≥0∞), ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 n0) (ENNReal.natCast_ne_top _), mul_one]
theorem windows {X : Type} {N m w bits D : ℕ} (p : PMF X) (f : X → Fin N → Fin w → Fin 256) (hf : p.map f = unif _)
    (K : X → List (ℕ × ℕ)) (hK : ∀ s, K s = keptOfN m bits w (f s)) (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m)
    (v : Fin D → Fin m) : p.toOuterMeasure {s | ¬ (K s).length < D ∧ ∀ k : Fin D, ((K s).getD k 0).1 = (v k : ℕ)} =
      p.toOuterMeasure {s | ¬ (K s).length < D} / m ^ D := by
  have E1 : {s | ¬ (K s).length < D ∧ ∀ k : Fin D, ((K s).getD k 0).1 = (v k : ℕ)} = f ⁻¹' (evSet (N := N) m bits w v : Set _) := by
    ext s
    rw [Set.mem_preimage, mem_coe, evSet, mem_filter]
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, hK, length_keptOf, drawsOf]
  have E2 : {s | ¬ (K s).length < D} =
      f ⁻¹' (univ.filter fun U : Fin N → Fin w → Fin 256 => ¬ (keptAt m bits w U).length < D : Finset _) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_coe, mem_filter, mem_univ, true_and, hK, length_keptOf]
  rw [E1, E2, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, hf, ← Nat.cast_pow]
  refine share _ _ _ (pow_ne_zero _ hm0.ne') ?_
  rw [card_ns hd hm hm0 v, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
theorem spent_fun : Stream.Spent = fun m s => (Stream.kept s m 0).length < 2 ^ 21 := rfl
theorem kept_is (m w bits : ℕ) (hw : w * nWords ≤ 2 ^ 25) (hb : w = (m.log2 + 1 + 7) / 8) (hbits : bits = m.log2 + 1) (s : Stream) :
    Stream.kept s m 0 = keptOfN m bits w (words w hw s) := by rw [kept_eq m w hw hb, hbits, keptOf_is]
theorem draws_of (m w bits : ℕ) (hw : w * nWords ≤ 2 ^ 25) (hb : w = (m.log2 + 1 + 7) / 8) (hbits : bits = m.log2 + 1)
    (hd : 2 ^ bits ∣ 256 ^ w) (hm : m ≤ 2 ^ bits) (hm0 : 0 < m) (v : Fin (2 ^ 21) → Fin m) :
    (unif Stream).toOuterMeasure {s | ¬ s.Spent m ∧ ∀ k : Fin (2 ^ 21), s.draw m k = (v k : ℕ)} =
      (unif Stream).toOuterMeasure {s | ¬ s.Spent m} / m ^ 2 ^ 21 := by
  have h := windows (unif Stream) (words w hw) (words_law w hw) (fun s => Stream.kept s m 0) (kept_is m w bits hw hb hbits) hd hm hm0 v
  rw [spent_fun, draw_fun]
  beta_reduce at h ⊢
  exact h
theorem draws_law : DrawsLaw := by
  intro m hm v
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact draws_of Moulin.P 6 44 (by norm_num [nWords]) (by rw [log2_P]) (by rw [log2_P]) (by norm_num) (by norm_num [Moulin.P])
      (by norm_num [Moulin.P]) v
  · exact draws_of q 3 23 (by norm_num [nWords]) (by rw [log2_q]) (by rw [log2_q]) (by norm_num) (by norm_num [q])
      (by norm_num [q]) v
end MoulinMajority.Linking.Defer
