import Sylvanite.Spec.Math.PkCert.Slots
/-!
NTT slots of negacyclic polynomials: conjugation, Gram elements, injectivity, slot sums. Pair sums `pairSum` come from
Gram elements; their half-slot average is the constant coefficient.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {F : Type} [Field F] {N h : ℕ} [NeZero N] {ι : Type} [Fintype ι] {ψ : F}

theorem slotEval_conj (hψ : IsPrimitiveRoot ψ (2 * N)) {k : ℕ} (hk : k < N) (a : Neg F N) :
    slotEval hψ k (conj a) = slotEval hψ (N - 1 - k) a :=
  evalAt_conj _ _ _ _ _ (slot_mul_rev hψ hk) a

theorem slotEval_gram (hψ : IsPrimitiveRoot ψ (2 * N)) {k : ℕ} (hk : k < N) (P : ι → Neg F N) :
    slotEval hψ k (gram P) = ∑ a, slotEval hψ k (P a) * slotEval hψ (N - 1 - k) (P a) := by
  simp [gram, slotEval_conj hψ hk]

/-- The sum over all slots is `N` times the constant coefficient. -/
theorem sum_slotEval (hψ : IsPrimitiveRoot ψ (2 * N)) (a : Neg F N) :
    ∑ k ∈ range N, slotEval hψ k a = N * cf a 0 := by
  have hN := NeZero.ne N
  have h2 : IsPrimitiveRoot (ψ ^ 2) N := hψ.pow (by omega) rfl
  simp only [slotEval, evalAt_eq_sum, RingHom.id_apply]
  rw [sum_comm, sum_eq_single (0 : Fin N) (fun i _ hi => ?_) (by simp)]
  · simp [cf_eq a (Nat.pos_of_ne_zero hN)]
  · have hne : (ψ ^ 2) ^ (i : ℕ) ≠ 1 := h2.pow_ne_one_of_pos_of_lt (by simpa using hi) i.2
    have : ∀ k, coeff a i * (ψ ^ (2 * k + 1)) ^ (i : ℕ)
        = coeff a i * ψ ^ (i : ℕ) * ((ψ ^ 2) ^ (i : ℕ)) ^ k := fun k => by ring
    rw [sum_congr rfl fun k _ => this k, ← mul_sum, geom_sum_eq hne, ← pow_mul, mul_comm (i : ℕ),
      pow_mul, h2.pow_eq_one]
    simp

/-- The NTT is injective. -/
theorem eq_of_slotEval (hψ : IsPrimitiveRoot ψ (2 * N)) {a b : Neg F N}
    (hab : ∀ k < N, slotEval hψ k a = slotEval hψ k b) : a = b := by
  have h2 : IsPrimitiveRoot (ψ ^ 2) N := hψ.pow (by have := NeZero.ne N; omega) rfl
  have hψ0 : ψ ≠ 0 := hψ.ne_zero (by have := NeZero.ne N; omega)
  have hr : rep (a - b) = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (range N)
      (v := fun k => ψ ^ (2 * k + 1)) (fun i hi j hj e => ?_) (by simpa using degree_rep (a - b))
      fun k hk => ?_
    · simp only [pow_succ, pow_mul] at e
      exact h2.pow_inj (by simpa using hi) (by simpa using hj)
        (by simpa [pow_succ] using mul_right_cancel₀ hψ0 e)
    · have := sub_eq_zero.2 (hab k (mem_range.1 hk))
      rw [← map_sub, ← mk_rep (a - b), slotEval, evalAt, AdjoinRoot.lift_mk] at this
      exact this
  rw [← sub_eq_zero, ← mk_rep (a - b), hr, map_zero]

theorem slotEval_selfConj (hψ : IsPrimitiveRoot ψ (2 * N)) (hN : N = 2 * h) (g : ℕ → F) {k : ℕ}
    (hk : k < N) : slotEval hψ k (selfConj N h g) = g 0 + ∑ j ∈ Ico 1 h,
      g j * ((ψ ^ (2 * k + 1)) ^ j + (ψ ^ (2 * (N - 1 - k) + 1)) ^ j) := by
  simp only [slotEval, selfConj, map_add, map_sum, evalAt_smul, map_sub, map_pow, evalAt_x,
    map_one, RingHom.id_apply, mul_one]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_Ico.1 hj
  have h1 := slot_mul_rev hψ hk
  have h2 := slot_pow hψ k
  set y := ψ ^ (2 * k + 1)
  set y' := ψ ^ (2 * (N - 1 - k) + 1)
  have : y ^ (N - j) = -y' ^ j := by
    calc y ^ (N - j) = y ^ (N - j) * (y * y') ^ j := by rw [h1]; simp
      _ = y ^ (N - j + j) * y' ^ j := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega), h2]; ring
  rw [this]; ring

/-- `S_c` of SPEC.md 8.2. -/
noncomputable def pairSum (hψ : IsPrimitiveRoot ψ (2 * N)) (n : ℕ) (P : ι → Neg F N) (c : ℕ) : F :=
  ∑ a, hat hψ n c (P a) * hat hψ n (N - 1 - c) (P a)

theorem pairSum_eq {n : ℕ} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n) (P : ι → Neg F N)
    {c : ℕ} (hc : c < N) : pairSum hψ n P c = hat hψ n c (gram P) := by
  subst hn
  rw [slotEval_gram hψ (brv_lt _ _), pairSum, hat, hat, brv_rev _ hc]

theorem pairSum_rev (hψ : IsPrimitiveRoot ψ (2 * N)) (n : ℕ) (P : ι → Neg F N) {c : ℕ}
    (hc : c < N) : pairSum hψ n P (N - 1 - c) = pairSum hψ n P c := by
  simp only [pairSum, show N - 1 - (N - 1 - c) = c by omega, mul_comm]

/-- Norm-only groups: `h⁻¹ ∑_{c < h} S_c` is the constant Gram coefficient. -/
theorem cf_gram_zero_pairSum {n : ℕ} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n)
    (hN : N = 2 * h) (P : ι → Neg F N) :
    (h : F)⁻¹ * ∑ c ∈ range h, pairSum hψ n P c = cf (gram P) 0 := by
  have h2N : (2 : F) * N ≠ 0 := by exact_mod_cast hψ.neZero'.out
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h2N
  have hh : (h : F) ≠ 0 := by
    have := right_ne_zero_of_mul h2N
    rw [hN] at this; push_cast at this; exact right_ne_zero_of_mul this
  have h1 : ∑ c ∈ range N, pairSum hψ n P c = N * cf (gram P) 0 := by
    rw [← sum_slotEval hψ, sum_congr rfl fun c hc => pairSum_eq hψ hn P (mem_range.1 hc)]
    subst hn
    conv_rhs => rw [← image_brv n]
    rw [sum_image fun a ha b hb => brv_injOn n (by simpa using ha) (by simpa using hb)]
  have h3 : ∑ c ∈ range N, pairSum hψ n P c = 2 * ∑ c ∈ range h, pairSum hψ n P c := by
    have e : range N = range (h + h) := by rw [hN, two_mul]
    rw [e, sum_range_add, two_mul, ← sum_range_reflect (fun c => pairSum hψ n P (h + c))]
    congr 1
    exact sum_congr rfl fun c hc => by
      have := mem_range.1 hc
      rw [← pairSum_rev hψ n P (c := c) (by omega)]; congr 1; omega
  rw [h3] at h1
  have e : (N : F) = 2 * h := by exact_mod_cast congrArg (Nat.cast : ℕ → F) hN
  rw [e, mul_assoc] at h1
  rw [mul_left_cancel₀ h2 h1, inv_mul_cancel_left₀ hh]

/-- The converse, for reductions of integer elements. -/
theorem pairSum_cast {n : ℕ} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n) (hN : N = 2 * h)
    (P : ι → Neg ℤ N) {c : ℕ} (hc : c < N) :
    pairSum hψ n (fun a => cast F (P a)) c = ((cf (gram P) 0 : ℤ) : F) + ∑ j ∈ Ico 1 h,
      (nttPoint n ψ c ^ j + (nttPoint n ψ c)⁻¹ ^ j) * ((cf (gram P) j : ℤ) : F) := by
  have hb : brv n c < N := hn ▸ brv_lt n c
  rw [pairSum_eq hψ hn _ hc, ← map_gram, gram_eq_selfConj hN, map_selfConj, ← gram_eq_selfConj hN,
    slotEval_selfConj hψ hN _ hb, nttPoint, inv_eq_of_mul_eq_one_right (slot_mul_rev hψ hb)]
  simp only [mul_comm, eq_intCast]

theorem eq_of_hat {n : ℕ} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n) {a b : Neg F N}
    (hab : ∀ c < N, hat hψ n c a = hat hψ n c b) : a = b :=
  eq_of_slotEval hψ fun k hk => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ((image_brv n).symm ▸ mem_range.2 (hn ▸ hk))
    exact hab c (hn ▸ mem_range.1 hc)

end Sylvanite.Math.PkCert
