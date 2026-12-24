import BalanceParameters
import PrimeData
/-! The value map of Section D.2, Lemma D2(iii), and the bound δ ≤ 2^-149 at the sets of D.5. -/
open Finset Counting Ring256 ShortVectorCount PrimeData
namespace OneMessageBalance
set_option exponentiation.threshold 512

/-- g = g₀ - X + X^a -/
noncomputable def Params.g (P : Params) : R := P.g₀ - x + x ^ P.a
/-- N_g, the norm of g -/
noncomputable def Params.N (P : Params) : ℕ := (Algebra.norm ℤ P.g).natAbs
/-- φ : R → R/g -/
noncomputable abbrev Params.φ (P : Params) : R →+* R ⧸ Ideal.span {P.g} := Ideal.Quotient.mk _

/-- a ternary element of weight t_c that passes the spectral test; 𝓒 is a subset of these -/
structure Params.Chal (P : Params) (c : R) : Prop where
  ternary : ∀ i, |coef c i| ≤ 1
  weight : #{i | coef c i ≠ 0} = P.tc
  spec : Spec c P.Γ

theorem norm_eq {g₀ a N z : ℕ} (hN : N.Prime) (hz : (z ^ 256 + 1) % N = 0) (hg : (g₀ + z ^ a) % N = z % N)
    (hmem : ∀ y : R ⧸ Ideal.span {(g₀ : R) - x + x ^ a}, y ^ a = y - g₀ → y ^ 256 = -1 → (N : R ⧸ Ideal.span {(g₀ : R) - x + x ^ a}) = 0)
    (hb : (g₀ + 2) ^ 512 < N ^ 4) : (Algebra.norm ℤ ((g₀ : R) - x + x ^ a)).natAbs = N := by
  have hsp : Spec ((g₀ : R) - x + x ^ a) (g₀ + 2) := fun ζ h => by
    have h1 := norm_root h
    have e : ev ζ h ((g₀ : R) - x + x ^ a) = g₀ - ζ + ζ ^ a := by simp [ev]
    have := norm_add_le (g₀ - ζ) (ζ ^ a); have := norm_sub_le (g₀ : ℂ) ζ
    simp_all; linarith
  have hN0 : (N : R) ∈ Ideal.span {(g₀ : R) - x + x ^ a} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    refine hmem (Ideal.Quotient.mk _ x) ?_ (by rw [← map_pow, x_pow, map_neg, map_one])
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ((g₀ : R) - x + x ^ a))
    rw [map_add, map_sub, map_pow, map_natCast] at this; linear_combination this
  let ψ : R →+* ZMod N := AdjoinRoot.lift (Int.castRingHom _) z (by
    have := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hz)
    rw [poly_def]; simpa using this)
  have hψ : ψ ((g₀ : R) - x + x ^ a) = 0 := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).2 hg
    simp only [ψ, map_add, map_sub, map_pow, map_natCast, AdjoinRoot.lift_root]
    push_cast at this; linear_combination this
  generalize (g₀ : R) - x + x ^ a = g at *
  have hNR : (N : R) ≠ 0 := fun e => by
    have := card_Rq hN.ne_zero
    have h2 := norm_nat N
    have := Module.Free.of_basis basis
    have := Module.Finite.of_basis basis
    rw [e, Algebra.norm_zero] at h2
    exact hN.ne_zero (by exact_mod_cast pow_eq_zero_iff (by norm_num) |>.1 h2.symm)
  have hg0 : g ≠ 0 := fun e => hNR (by simpa [e] using hN0)
  have d1 : (Algebra.norm ℤ g).natAbs ∣ N ^ 256 := by
    have := Int.natAbs_dvd_natAbs.2 (map_dvd (Algebra.norm ℤ) (Ideal.mem_span_singleton.1 hN0))
    rwa [norm_nat, Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hN).1 d1
  have h0 : j ≠ 0 := by
    rintro rfl
    rw [← card_quot hg0, pow_zero, Nat.card_eq_one_iff_unique, Ideal.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top] at hj
    have := Fact.mk hN
    exact (hj.1.map ψ).ne_zero hψ
  have h1 : (N ^ j) ^ 2 < N ^ 4 := by
    have h2 : nsq g ≤ (g₀ + 2) ^ 2 := by
      have := nsq_mul_le hsp 1
      rw [mul_one, nsq_one, Int.cast_one, mul_one] at this; exact_mod_cast this
    have := (norm_sq_le g).trans (pow_le_pow_left₀ (nsq_nonneg g) h2 256)
    rw [← pow_mul, ← Int.natAbs_sq, hj] at this
    exact lt_of_le_of_lt (by exact_mod_cast this) hb
  rw [← pow_mul, Nat.pow_lt_pow_iff_right hN.one_lt] at h1
  rw [hj, show j = 1 by omega, pow_one]

theorem N_eq : ∀ P ∈ sets, P.N = normS ∧ P.tc = 24 ∨ P.N = normL ∧ P.tc = 62 := by
  have s := norm_eq (g₀ := 11) (a := 15) (z := rootS) normS_prime (by decide +kernel) (by decide +kernel)
    (fun y h h' => normS_eq_zero y (by simpa using h) h') (by decide +kernel)
  have l := norm_eq (g₀ := 17) (a := 2) (z := rootL) normL_prime (by decide +kernel) (by decide +kernel)
    (fun y h h' => normL_eq_zero y (by simpa using h) h') (by decide +kernel)
  simp only [sets, List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [.inl ⟨s, rfl⟩, .inl ⟨s, rfl⟩, .inl ⟨s, rfl⟩, .inr ⟨l, rfl⟩, .inr ⟨l, rfl⟩, .inr ⟨l, rfl⟩]

/-- In every set N_g is prime and R/g has N_g elements, and N_g exceeds (2√t_c)^256 and 2^800. -/
theorem N_prime : ∀ P ∈ sets, P.N.Prime ∧ Nat.card (R ⧸ Ideal.span {P.g}) = P.N ∧
    (4 * P.tc) ^ 128 < P.N ∧ 2 ^ 800 < P.N := by
  intro P hP
  have h : P.N.Prime ∧ (4 * P.tc) ^ 128 < P.N ∧ 2 ^ 800 < P.N := by
    rcases N_eq P hP with ⟨e, t⟩ | ⟨e, t⟩ <;> rw [e, t]
    exacts [⟨normS_prime, by decide +kernel, by decide +kernel⟩, ⟨normL_prime, by decide +kernel, by decide +kernel⟩]
  refine ⟨h.1, card_quot fun e => h.1.ne_zero ?_, h.2⟩
  have := Module.Free.of_basis basis
  have := Module.Finite.of_basis basis
  simp [Params.N, e]

theorem q_prime : ∀ P ∈ sets, P.q₁.Prime ∧ P.q₂.Prime := by
  simp only [sets, List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨prime_20675789, prime_1445667989⟩, ⟨prime_20675789, prime_1602825517⟩, ⟨prime_20675789, prime_1819898669⟩,
    ⟨prime_37657973, prime_3939101461⟩, ⟨prime_37657973, prime_4253383733⟩, ⟨prime_37657973, prime_24674950477⟩]

theorem nsq_diff {P : Params} {c c' : R} (h : P.Chal c) (h' : P.Chal c') : nsq (c - c') ≤ 4 * P.tc := by
  have key : ∀ c, P.Chal c → ∑ i, coef c i ^ 2 ≤ P.tc := fun c h => by
    rw [← h.weight, card_filter]; push_cast
    refine sum_le_sum fun i _ => ?_
    split_ifs with e
    · exact (sq_le_one_iff_abs_le_one _).2 (h.ternary i)
    · simp [not_not.1 e]
  have : nsq (c - c') ≤ ∑ i, (2 * coef c i ^ 2 + 2 * coef c' i ^ 2) := sum_le_sum fun i _ => by
    have : coef (c - c') i = coef c i - coef c' i := by simp [coef]
    rw [this]; nlinarith [sq_nonneg (coef c i + coef c' i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith [key c h, key c' h']

/-- Lemma D2(iii) at the sets of D.5 -/
theorem diff_invertible {P : Params} (hP : P ∈ sets) {c c' : R} (h : P.Chal c) (h' : P.Chal c') (hne : c ≠ c') :
    P.φ (c - c') ≠ 0 ∧ IsUnit (red P.q₁ (c - c')) := by
  have h0 := sub_ne_zero.2 hne
  have hs := nsq_diff h h'
  obtain ⟨-, -, -, ⟨h5, -, -, -, h4⟩, -⟩ := sets_check P hP
  refine ⟨fun e => ?_, isUnit_red (q_prime P hP).1 h5 h0 (hs.trans_lt (by exact_mod_cast h4))⟩
  have hd := map_dvd (Algebra.norm ℤ) (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 e))
  have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 ((Algebra.norm_ne_zero_iff_of_basis basis).2 h0)) (Int.natAbs_dvd_natAbs.2 hd)
  have h2 := (norm_sq_le _).trans (pow_le_pow_left₀ (nsq_nonneg _) hs 256)
  rw [show 256 = 128 * 2 from rfl, pow_mul, ← Int.natAbs_sq] at h2
  have h3 : (Algebra.norm ℤ (c - c')).natAbs ≤ (4 * P.tc) ^ 128 := by
    exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  exact absurd (h1.trans h3) (not_le.2 (N_prime P hP).2.2.1)

/-- δ ≤ 2^-149 for the first two quantities: all but that fraction of the matrices bind on 𝓑₁, and on 𝓑₂ -/
theorem binds_sets {P : Params} (hP : P ∈ sets) :
    prob (fun M : Mat P.q₁ P.μ₁ P.l₁ => ¬ Binds M P.u₁ P.s₁ P.e₁) ≤ 1 / 2 ^ 149 ∧
    prob (fun M : Mat P.q₂ P.μ₂ P.l₂ => ¬ Binds M P.u₂ P.s₂ P.e₂) ≤ 1 / 2 ^ 149 := by
  obtain ⟨⟨p1, r1⟩, ⟨p2, r2⟩, -⟩ := radii (sets_check P hP)
  obtain ⟨-, y1, y2, ⟨m1, m2, k1, k2, -⟩, b1, b2, -⟩ := sets_check P hP
  obtain ⟨q1, q2⟩ := q_prime P hP
  have k1' : 16 * (P.u₁' : ℝ) < P.q₁ := by exact_mod_cast k1
  have k2' : 16 * (P.u₂' : ℝ) < P.q₂ := by exact_mod_cast k2
  constructor
  · refine (binds_prob q1 m1 _ _ p1 (by linarith [r1.1])).trans ((bound_le q1.pos p1 r1 y1).trans ?_)
    exact ((Rat.cast_le (K := ℝ)).2 b1).trans (by norm_num)
  · refine (binds_prob q2 m2 _ _ p2 (by linarith [r2.1])).trans ((bound_le q2.pos p2 r2 y2).trans ?_)
    exact ((Rat.cast_le (K := ℝ)).2 b2).trans (by norm_num)
end OneMessageBalance
#print axioms OneMessageBalance.N_prime
#print axioms OneMessageBalance.diff_invertible
#print axioms OneMessageBalance.binds_sets
