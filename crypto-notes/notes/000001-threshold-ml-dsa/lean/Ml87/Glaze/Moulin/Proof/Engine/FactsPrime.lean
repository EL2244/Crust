import Ml87.Glaze.Moulin.Proof.Engine.Old
-- A copy of `Moulin.Proof.Engine.FactsPrime`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset

theorem lucasList (p a : ℕ) (L : List ℕ) (hL : L.prod = p - 1) (hP : ∀ r ∈ L, r.Prime)
    (h1 : (a : ZMod p) ^ (p - 1) = 1) (h2 : ∀ r ∈ L, (a : ZMod p) ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p a h1
  intro r hr hd
  rw [← hL] at hd
  obtain ⟨b, hb, hrb⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hr)).mp hd
  rw [(Nat.prime_dvd_prime_iff_eq hr (hP b hb)).mp hrb]
  exact h2 b hb

theorem prime_q : q.Prime := prime_P

theorem prime_244644271 : (244644271 : ℕ).Prime := by
  apply lucasList 244644271 3 [2, 3, 5, 13, 627293] (by norm_num)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime_π0 : π0.Prime := by
  apply lucasList 1125899906842033 5 [2, 2, 2, 2, 3, 7, 13697, 244644271] (by norm_num)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_244644271⟩
  · reduce_mod_char
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime_π1 : π1.Prime := by
  apply lucasList 17179869041 3 [2, 2, 2, 2, 5, 6553, 32771] (by norm_num)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime_π2 : π2.Prime := by
  apply lucasList 17179868977 7 [2, 2, 2, 2, 3, 17, 467, 45083] (by norm_num)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide
theorem prime_π3 : π3.Prime := by
  apply lucasList 70368744176561 6 [2, 2, 2, 2, 5, 401, 1307, 1678301] (by norm_num)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · reduce_mod_char
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide

theorem coprime_π0_π1 : Nat.Coprime π0 π1 := by norm_num
theorem coprime_π01_π2 : Nat.Coprime (π0 * π1) π2 := by norm_num
theorem coprime_QK_π3 : Nat.Coprime QK π3 := by norm_num
theorem Q0_dvd_QK : Q0 ∣ QK := ⟨π0, by norm_num⟩
theorem QK_dvd_Q : QK ∣ Q := dvd_mul_right _ _
theorem Q0_dvd_Q : Q0 ∣ Q := Q0_dvd_QK.trans QK_dvd_Q
theorem coprime_q : IsCoprime (q : ℤ) Q := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
end Moulin.Engine
