import Refine.SeedEngine.Proof.Fields.Calc
/-! # The powers of the root under the degree of a monic modulus are a basis -/
noncomputable section
namespace Refine.SeedEngine.Proof.Rings
open Finset Polynomial

theorem coeffs_zero {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic) {d : ℕ} (hd : f.natDegree = d) (c : ℕ → R)
    (h : ∑ i ∈ range d, AdjoinRoot.of f (c i) * AdjoinRoot.root f ^ i = 0) : ∀ i < d, c i = 0 := by
  subst hd
  intro i hi
  have li := Fintype.linearIndependent_iff.1 (AdjoinRoot.powerBasis' hf).basis.linearIndependent (fun j => c j) (by
    rw [← h, Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl)
  exact li ⟨i, hi⟩

theorem card_adjoin {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic) : Nat.card (AdjoinRoot f) = Nat.card R ^ f.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasis' hf).basis.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin]
  rfl

theorem monic_K : (X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).Monic := by monicity!
theorem degree_K : (X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 256 := by compute_degree!
theorem card_K : Nat.card K = 2 ^ 256 := by rw [card_adjoin monic_K, degree_K, Nat.card_zmod]

theorem bits_inj {R : Type} [CommRing R] [CharP R 2] {z : R} {m : ℕ} (h : ∀ c < 2 ^ m, digits z c = 0 → c = 0) {a b : ℕ}
    (ha : a < 2 ^ m) (hb : b < 2 ^ m) (e : digits z a = digits z b) : a = b :=
  Nat.xor_eq_zero_iff.1 (h _ (Nat.xor_lt_two_pow ha hb) (by rw [digits_xor, e, CharTwo.add_self_eq_zero]))

theorem _root_.Refine.SeedEngine.Proof.digits_gen_inj {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : digits gen a = digits gen b) : a = b := by
  refine bits_inj (fun c hc e => Nat.eq_of_testBit_eq fun i => ?_) ha hb h
  rw [Nat.zero_testBit]
  by_cases hi : i < 256
  · have := coeffs_zero monic_K degree_K (fun i => ((c.testBit i).toNat : ZMod 2)) (by
      rw [← e, digits_eq gen hc]
      exact sum_congr rfl fun i _ => by rw [map_natCast]; rfl) i hi
    revert this
    cases c.testBit i <;> simp
  · exact Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem digits_two {R : Type} [CommRing R] (z : R) : digits z 2 = z := by simpa using digits_shift z 1 1

/-- The modulus of K, one bit for each term. -/
def modK : ℕ := 2 ^ 256 + 1061

theorem digits_modK : digits gen modK = 0 := by
  have e : modK = 1061 + 2 ^ 256 * 1 := by decide +kernel
  have low : digits gen 1061 = gen ^ 10 + gen ^ 5 + gen ^ 2 + 1 := by
    rw [show 1061 = 1 + 2 ^ 2 * (1 + 2 ^ 3 * (1 + 2 ^ 5 * 1)) by norm_num, digits_add gen (by norm_num), digits_add gen (by norm_num),
      digits_add gen (by norm_num), digits_one]
    ring
  have root := AdjoinRoot.eval₂_root (X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at root
  rw [e, digits_add gen (by norm_num), digits_one, low, ← root, gen]
  ring

/-- x ^ e as a number. -/
def genPow (e : ℕ) : ℕ := powBy (mulBits 256 modK) 2 e
theorem digits_genPow (e : ℕ) : digits gen (genPow e) = gen ^ e := by rw [genPow, digits_powBits digits_modK, digits_two]

end Refine.SeedEngine.Proof.Rings
