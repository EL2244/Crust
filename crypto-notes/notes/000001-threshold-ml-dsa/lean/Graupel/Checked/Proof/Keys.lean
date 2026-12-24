import Graupel.Checked.Statement
import Graupel.PairedLock.Proof.Leader

namespace Graupel.Checked

lemma same_residue {p e : ℕ} (hp : p.Prime) {δ t α α' : ℤ} (hδ : ¬ (p : ℤ) ^ e ∣ δ)
    (h1 : (p : ℤ) ^ e ∣ α * δ - t) (h2 : (p : ℤ) ^ e ∣ α' * δ - t) : (p : ℤ) ∣ α - α' := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨j, hj, x, hx, hnx⟩ := PairedLock.exists_digit δ e hδ
  have hz : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h3 : (p : ℤ) ^ e ∣ (p : ℤ) ^ j * ((α - α') * x) := by
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := h2
    exact ⟨u - v, by rw [hx] at hu hv; linear_combination hu - hv⟩
  have h4 : (p : ℤ) ^ j * p ∣ (p : ℤ) ^ j * ((α - α') * x) := by
    rw [← pow_succ]
    exact (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hj)).trans h3
  exact (hpi.dvd_or_dvd ((mul_dvd_mul_iff_left hz).mp h4)).resolve_right hnx

lemma dvd_of_mulVec {p n : ℕ} (hp : p.Prime) {L : Matrix (Fin n) (Fin n) ℤ}
    (hL : ¬ (p : ℤ) ∣ L.det) {x : Fin n → ℤ} (h : ∀ i, (p : ℤ) ∣ L.mulVec x i) (j : Fin n) :
    (p : ℤ) ∣ x j := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have e1 : L.adjugate.mulVec (L.mulVec x) = L.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e2 : (p : ℤ) ∣ L.adjugate.mulVec (L.mulVec x) j := by
    show (p : ℤ) ∣ ∑ i, L.adjugate j i * L.mulVec x i
    exact Finset.dvd_sum fun i _ => (h i).mul_left _
  rw [e1] at e2
  exact (hpi.dvd_or_dvd (by simpa using e2)).resolve_left hL

theorem oneTimeKey : OneTimeKeyClaim := by
  intro p e n m hp Ω _ _ K hK L hL δ t hδ
  by_cases hne : ∃ ω₀ : Fin n → Ω, ∀ i, (p : ℤ) ^ e ∣ (L.mulVec fun j => K (ω₀ j)) i * δ - t i
  · obtain ⟨ω₀, h0⟩ := hne
    calc _ ≤ (Fintype.piFinset fun j => Finset.univ.filter fun ω : Ω => (p : ℤ) ∣ K ω - K (ω₀ j)).card := by
          refine Finset.card_le_card fun ω hω => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hω ⊢
          refine dvd_of_mulVec hp hL (x := fun j => K (ω j) - K (ω₀ j)) fun i => ?_
          have := same_residue hp hδ (hω i) (h0 i)
          have e : (fun j => K (ω j) - K (ω₀ j)) = (fun j => K (ω j)) - fun j => K (ω₀ j) := rfl
          rw [e, Matrix.mulVec_sub]
          exact this
      _ ≤ ∏ _j : Fin n, m := by
          rw [Fintype.card_piFinset]
          exact Finset.prod_le_prod' fun j _ => hK _
      _ = m ^ n := by simp
  · have : (Finset.univ.filter fun ω : Fin n → Ω =>
        ∀ i, (p : ℤ) ^ e ∣ (L.mulVec fun j => K (ω j)) i * δ - t i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ω _ h => hne ⟨ω, h⟩
    simp [this]

end Graupel.Checked
