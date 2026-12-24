import Sylvanite.Spec.Lemmas.Math.PkCert.GroupMore
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ntt
/-!
Odd powers of a primitive 2N-th root are roots of X^N + 1; `gram` as a `selfConj` element when N = 2h; bit reversal
`brv` permutes the indices below 2^n.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {F : Type} [Field F] {N h : ℕ} [NeZero N] {ι : Type} [Fintype ι] {ψ : F}

theorem slot_pow (hψ : IsPrimitiveRoot ψ (2 * N)) (k : ℕ) : (ψ ^ (2 * k + 1)) ^ N = -1 := by
  have h1 : ψ ^ N = -1 :=
    (hψ.pow (by have := NeZero.ne N; omega) (mul_comm 2 N)).eq_neg_one_of_two_right
  rw [← pow_mul, mul_comm, pow_mul, h1]
  exact Odd.neg_one_pow ⟨k, rfl⟩

omit [NeZero N] in
theorem slot_mul_rev (hψ : IsPrimitiveRoot ψ (2 * N)) {k : ℕ} (hk : k < N) :
    ψ ^ (2 * k + 1) * ψ ^ (2 * (N - 1 - k) + 1) = 1 := by
  rw [← pow_add, show 2 * k + 1 + (2 * (N - 1 - k) + 1) = 2 * N by omega, hψ.pow_eq_one]

/-- The self-conjugate element `g 0 + ∑_{1 ≤ j < h} g j (X^j + X^(-j))`. -/
noncomputable def selfConj {A : Type} [CommRing A] (N h : ℕ) [NeZero N] (g : ℕ → A) : Neg A N :=
  g 0 • 1 + ∑ j ∈ Ico 1 h, g j • (x A N ^ j - x A N ^ (N - j))

theorem cf_selfConj' {A : Type} [CommRing A] [Nontrivial A] (hN : N = 2 * h) (g : ℕ → A) {j : ℕ}
    (hj : j < N) :
    cf (selfConj N h g) j = if j < h then g j else if j = h then 0 else -g (N - j) := by
  have hx : ∀ i < N, cf (x A N ^ i) j = if i = j then 1 else 0 := fun i hi => by
    have := coeff_x_pow (A := A) ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Fin.ext_iff] at this
    exact this
  have hl : ∀ a : Neg A N, cf a j = coeff a ⟨j, hj⟩ := fun a => rfl
  have h0 := hx 0 (by omega)
  rw [pow_zero] at h0
  rw [hl, selfConj, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    ← hl, h0]
  have : ∀ i ∈ Ico 1 h, coeff (g i • (x A N ^ i - x A N ^ (N - i))) ⟨j, hj⟩
      = (if i = j then g i else 0) - if i = N - j then g i else 0 := fun i hi => by
    have := mem_Ico.1 hi
    rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, ← hl, ← hl, hx i (by omega),
      hx (N - i) (by omega), smul_eq_mul, mul_sub]
    simp only [mul_ite, mul_one, mul_zero, show N - i = j ↔ i = N - j by omega]
  rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_Ico, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> first | omega | simp_all

theorem gram_eq_selfConj (hN : N = 2 * h) (P : ι → Neg ℤ N) :
    gram P = selfConj N h (cf (gram P)) := by
  refine coeff.injective (funext fun j => ?_)
  rw [← cf_eq _ j.2, ← cf_eq _ j.2, cf_selfConj' hN _ j.2]
  split_ifs with h1 h2
  · rfl
  · rw [h2, cf_gram_half hN]
  · rw [cf_gram_rev P (by omega) j.2, neg_neg]

theorem map_selfConj {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    Neg.map f (selfConj N h g) = selfConj N h fun j => f (g j) := by
  simp [selfConj, Neg.map, evalAt_x, Algebra.smul_def, evalAt_of]

theorem brv_lt (n k : ℕ) : brv n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [brv]
  | succ n ih =>
    have := ih (k / 2)
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp only [brv, e, pow_succ] <;> omega

theorem brv_rev (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) : brv n (2 ^ n - 1 - k) = 2 ^ n - 1 - brv n k := by
  induction n generalizing k with
  | zero => simp [brv]
  | succ n ih =>
    rw [pow_succ] at hk
    have h1 := ih (k := k / 2) (by omega)
    have h2 := brv_lt n (k / 2)
    have h3 : (2 ^ (n + 1) - 1 - k) / 2 = 2 ^ n - 1 - k / 2 := by rw [pow_succ]; omega
    have h4 : (2 ^ (n + 1) - 1 - k) % 2 = 1 - k % 2 := by rw [pow_succ]; omega
    rw [brv, brv, h3, h4, h1, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp only [e] <;> omega

theorem brv_injOn (n : ℕ) {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (e : brv n a = brv n b) :
    a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    rw [pow_succ] at ha hb
    have h1 := brv_lt n (a / 2)
    have h2 := brv_lt n (b / 2)
    have h3 := ih (a := a / 2) (b := b / 2) (by omega) (by omega)
    rw [brv, brv] at e
    rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;>
      rcases Nat.mod_two_eq_zero_or_one b with eb | eb <;> rw [ea, eb] at e <;> omega

theorem image_brv (n : ℕ) : (range (2 ^ n)).image (brv n) = range (2 ^ n) :=
  eq_of_subset_of_card_le (fun _ hk => by
      obtain ⟨c, -, rfl⟩ := mem_image.1 hk; exact mem_range.2 (brv_lt _ _))
    (by rw [card_image_of_injOn fun a ha b hb =>
      brv_injOn n (by simpa using ha) (by simpa using hb)])

end Sylvanite.Math.PkCert
