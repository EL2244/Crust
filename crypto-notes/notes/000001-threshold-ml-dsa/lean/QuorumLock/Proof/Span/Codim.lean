import QuorumLock.Proof.Span.BoundTwo
import QuorumLock.Proof.Span.Interpolation
/-! # The exponent of the first bound -/
open Finset
open scoped BigOperators

namespace QuorumLock

theorem codim_attained {K r n g D : ℕ} (h : ∃ (N : ℕ) (e : Fin K → ℕ), Admissible r n g D N e) :
    ∃ (N : ℕ) (e : Fin K → ℕ), Admissible r n g D N e ∧ codim K r n g D = fixedCount r N e := by
  have hne : {c | ∃ (N : ℕ) (e : Fin K → ℕ), Admissible r n g D N e ∧ c = fixedCount r N e}.Nonempty := by
    obtain ⟨N, e, he⟩ := h; exact ⟨_, N, e, he, rfl⟩
  obtain ⟨N, e, he, hc⟩ := Nat.sInf_mem hne
  exact ⟨N, e, he, hc⟩

theorem codim_le {K r n g D N : ℕ} {e : Fin K → ℕ} (h : Admissible r n g D N e) : codim K r n g D ≤ fixedCount r N e :=
  Nat.sInf_le ⟨N, e, h, rfl⟩

theorem partialSum_le_totalSum {K : ℕ} (e : Fin K → ℕ) (j : Fin K) : partialSum e j ≤ totalSum e :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> simp

theorem fixedCount_ge (r N K : ℕ) (e : Fin K → ℕ) (hK1 : 1 ≤ K) (hN : 2 * totalSum e + 2 ≤ N) :
    (r : ℤ) * (K - 1) - 2 * K < 2 * (fixedCount r N e : ℤ) := by
  set c : Fin K → ℕ := fun j => (r * (partialSum e j + e j + 1) + N - 1) / N with hcdef
  have hNpos : 0 < N := by omega
  have hc : ∀ j, (N : ℤ) * c j ≤ r * (totalSum e + e j + 1) + N - 1 := by
    intro j
    have h1 : c j * N ≤ r * (partialSum e j + e j + 1) + N - 1 := Nat.div_mul_le_self _ _
    have h2 := partialSum_le_totalSum e j
    have h3 : r * (partialSum e j + e j + 1) ≤ r * (totalSum e + e j + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : ((r * (partialSum e j + e j + 1) + N - 1 : ℕ) : ℤ) = (r * (partialSum e j + e j + 1) : ℕ) + N - 1 := by omega
    have h5 : ((c j * N : ℕ) : ℤ) ≤ (r * (partialSum e j + e j + 1) : ℕ) + N - 1 := by rw [← h4]; exact_mod_cast h1
    push_cast at h5 h3 ⊢
    nlinarith
  have hsum : (N : ℤ) * ∑ j, (c j : ℤ) ≤ r * (K * totalSum e + totalSum e + K) + K * (N - 1) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j _ => hc j) (le_of_eq ?_)
    have : ∑ j : Fin K, (e j : ℤ) = totalSum e := by unfold totalSum; push_cast; rfl
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, this]
    ring
  have hK : (2 : ℤ) * (K + 1) * totalSum e + 2 * (K + 1) ≤ (K + 1) * N := by
    have : ((2 * totalSum e + 2 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    push_cast at this; nlinarith
  have h2c : 2 * ∑ j, (c j : ℤ) < r * (K + 1) + 2 * K := by
    have hN' : (0 : ℤ) < N := by exact_mod_cast hNpos
    have hr0 : (0 : ℤ) ≤ r := by positivity
    have hK' : (1 : ℤ) ≤ K := by exact_mod_cast hK1
    have : (N : ℤ) * (2 * ∑ j, (c j : ℤ)) < N * (r * (K + 1) + 2 * K) := by nlinarith
    exact lt_of_mul_lt_mul_left this hN'.le
  have hterm : ∀ j, (r : ℤ) - c j ≤ ((r - needed r N e j : ℕ) : ℤ) := by
    intro j; unfold needed; simp only [hcdef]; omega
  have hcs : (r : ℤ) * K - ∑ j, (c j : ℤ) ≤ fixedCount r N e := by
    unfold fixedCount; push_cast
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this ⊢
    linarith
  nlinarith

theorem codim_closed_form : CodimClosedForm := by
  intro K r n f g hK1 hn hg h
  obtain ⟨N, e, he, hc⟩ := codim_attained h
  rw [hc]
  obtain ⟨_, h2, _, h4⟩ := he
  exact fixedCount_ge r N K e hK1 (by omega)

theorem no_large_relation : NoLargeRelation := by
  intro F _ ι G _ _ _ x K D H hlt ⟨S, grp, lam, _, _, hmeet, _, _⟩
  classical
  have h1 : Fintype.card G ≤ S.card := by
    have := Finset.card_le_card_of_surjOn grp (s := S) (t := Finset.univ) (fun g _ => by
      obtain ⟨a, ha, hg⟩ := hmeet g; exact ⟨a, ha, hg⟩)
    simpa using this
  have h2 : S.card ≤ Fintype.card ι + 1 := (Finset.card_le_univ S).trans (by simp)
  omega

theorem no_single_message : NoSingleMessage := by
  intro F _ ι G _ _ x K D H hx h0 hrel
  classical
  obtain ⟨S, grp, lam, hn, hlam, _, hsz, hsum⟩ := hrel
  have hS : S.card ≤ D := by
    have := hsz default
    have e : S.filter (fun a => grp a = default) = S :=
      Finset.filter_true_of_mem fun a _ => Subsingleton.elim _ _
    rwa [e] at this
  have hz := Interp.vandermonde_indep (point_injOn x hx h0 S) hS lam (fun i hi => by
    have := congrFun (congrFun hsum 0) ⟨i, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, mult, Fin.cons_zero, one_mul,
      Pi.zero_apply] at this
    exact this)
  exact hlam none hn (hz none hn)

end QuorumLock
