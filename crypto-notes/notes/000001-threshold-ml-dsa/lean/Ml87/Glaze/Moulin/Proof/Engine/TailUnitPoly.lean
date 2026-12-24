import Ml87.Glaze.Moulin.Engine.Ring
-- A copy of `Moulin.Proof.Engine.TailUnitPoly`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem factor_degree {k D : ℕ} (hp2 : p ≠ 2) (hD : ∀ d, 0 < d → 2 ^ (k + 1) ∣ p ^ d - 1 → D ≤ d)
    {g : (ZMod p)[X]} (hg : Irreducible g) (hdvd : g ∣ X ^ (2 ^ k) + 1) : D ≤ g.natDegree := by
  have := Fact.mk hg
  have hg0 : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg0
  have : Module.Finite (ZMod p) (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod p)
  let : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Module.card_fintype pb.basis, ZMod.card, Fintype.card_fin]; rfl
  set β := AdjoinRoot.root g with hβdef
  have hβ : β ^ (2 ^ k) = -1 := by
    obtain ⟨q, hq⟩ := hdvd
    have h2 : AdjoinRoot.mk g (X ^ 2 ^ k + 1) = 0 := by rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hne : (-1 : AdjoinRoot g) ≠ 1 := by
    intro h
    have h2 : algebraMap (ZMod p) (AdjoinRoot g) 2 = algebraMap (ZMod p) (AdjoinRoot g) 0 := by
      rw [map_ofNat, map_zero]; linear_combination -h
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast (algebraMap (ZMod p) (AdjoinRoot g)).injective h2
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h2'
    rcases (Nat.dvd_prime Nat.prime_two).1 this with h | h
    · exact hp.out.one_lt.ne' h
    · exact hp2 h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf β = 2 ^ (k + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hβ]; exact hne
    · rw [pow_succ, pow_mul, hβ]; norm_num
  have hβ0 : β ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hβ; exact hne (by simpa using hβ.symm)
  have h1 := FiniteField.pow_card_sub_one_eq_one β hβ0
  rw [hcard] at h1
  have := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at this
  exact hD _ (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hg)) this

theorem unit_of_coprime {n : ℕ} (s : ℤ[X]) (h : IsCoprime (s.map (Int.castRingHom (ZMod p))) (X ^ n + 1)) :
    ∃ u z : AdjoinRoot (cyc n), AdjoinRoot.mk _ s * u - 1 = (p : ℤ) • z := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨A, rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) a
  obtain ⟨B, rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) b
  have hr : (A * s + B * cyc n - 1).map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, cyc, Polynomial.map_pow,
      Polynomial.map_X, map_one]
    linear_combination hab
  have hdiv : C (p : ℤ) ∣ A * s + B * cyc n - 1 := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => Polynomial.coeff q i) hr
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
  obtain ⟨r, hr'⟩ := hdiv
  refine ⟨AdjoinRoot.mk _ A, AdjoinRoot.mk _ r, ?_⟩
  have e : AdjoinRoot.mk (cyc n) (A * s + B * cyc n - 1) = AdjoinRoot.mk (cyc n) (C (p : ℤ) * r) := by rw [hr']
  rw [map_sub, map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one, map_mul] at e
  rw [mul_comm, e, zsmul_eq_mul]
  simp

def polyOf {n : ℕ} (x : Fin n → ℤ) : (ZMod p)[X] := ∑ i, C (x i : ZMod p) * X ^ i.val

theorem coeff_polyOf {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : (polyOf (p := p) x).coeff i = x i := by
  simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm))) (by simp)]
  simp

theorem low_fixed {n D : ℕ} {g : (ZMod p)[X]} (hD : D ≤ g.natDegree) {x y : Fin n → ℤ} (hx : g ∣ polyOf (p := p) x)
    (hy : g ∣ polyOf (p := p) y) (hxy : ∀ i : Fin n, D ≤ i.val → x i = y i) (i : Fin n) : (x i : ZMod p) = y i := by
  have hd : g ∣ polyOf (p := p) (x - y) := by
    have : polyOf (p := p) (x - y) = polyOf x - polyOf y := by
      simp only [polyOf, Pi.sub_apply, Int.cast_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [this]; exact dvd_sub hx hy
  have hlt : (polyOf (p := p) (x - y)).degree < D := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · subst h; simp [hxy j hm]
    · rfl
  have h0 : polyOf (p := p) (x - y) = 0 := by
    by_contra h
    have := Polynomial.natDegree_le_of_dvd hd h
    have h2 := (Polynomial.natDegree_lt_iff_degree_lt h).2 (lt_of_lt_of_le hlt (by exact_mod_cast le_refl (D : WithBot ℕ)))
    omega
  have := coeff_polyOf (p := p) (x - y) i
  rw [h0, Polynomial.coeff_zero, Pi.sub_apply, Int.cast_sub] at this
  exact (sub_eq_zero.1 this.symm)

theorem X_pow_add_one_ne_zero {n : ℕ} (hn : n ≠ 0) : (X ^ n + 1 : (ZMod p)[X]) ≠ 0 := by
  rw [← C_1]; exact (monic_X_pow_add_C 1 hn).ne_zero

theorem card_factors_le {n : ℕ} (hn : n ≠ 0) : (UniqueFactorizationMonoid.factors (X ^ n + 1 : (ZMod p)[X])).card ≤ n := by
  have hF := X_pow_add_one_ne_zero (p := p) hn
  set t := UniqueFactorizationMonoid.factors (X ^ n + 1 : (ZMod p)[X]) with ht
  have hprod := UniqueFactorizationMonoid.factors_prod hF
  have h0 : (0 : (ZMod p)[X]) ∉ t := fun h => (UniqueFactorizationMonoid.irreducible_of_factor _ h).ne_zero rfl
  have hdeg : (t.map natDegree).sum = n := by
    rw [← Polynomial.natDegree_multiset_prod _ h0,
      Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hprod), ← C_1]
    exact Polynomial.natDegree_X_pow_add_C
  have h1 : ∀ g ∈ t, 1 ≤ natDegree g := fun g hg =>
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible
      (UniqueFactorizationMonoid.irreducible_of_factor g hg))
  calc t.card = (t.map fun _ => (1 : ℕ)).sum := by simp
    _ ≤ (t.map natDegree).sum := Multiset.sum_map_le_sum_map _ _ h1
    _ = n := hdeg

theorem factor_of_not_unit {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℤ)
    (h : ¬ ∃ u z : AdjoinRoot (cyc n), (∑ i, x i • AdjoinRoot.root (cyc n) ^ i.val) * u - 1 = (p : ℤ) • z) :
    ∃ g ∈ UniqueFactorizationMonoid.factors (X ^ n + 1 : (ZMod p)[X]), g ∣ polyOf x := by
  by_contra hno
  have hF := X_pow_add_one_ne_zero (p := p) hn
  have hs : (∑ i, C (x i) * X ^ i.val : ℤ[X]).map (Int.castRingHom (ZMod p)) = polyOf x := by
    simp [polyOf, Polynomial.map_sum]
  have hm : AdjoinRoot.mk (cyc n) (∑ i, C (x i) * X ^ i.val) = ∑ i, x i • AdjoinRoot.root (cyc n) ^ i.val := by
    simp [map_sum]
  refine h (hm ▸ unit_of_coprime _ (hs ▸ IsCoprime.symm (isCoprime_of_irreducible_dvd (fun h => hF h.1) fun z hz h1 h2 => ?_)))
  obtain ⟨g, hg, hzg⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hF hz h1
  exact hno ⟨g, hg, hzg.symm.dvd.trans h2⟩

theorem order_π0 (d : ℕ) (hd : 0 < d) (h : 2 ^ (14 + 1) ∣ π0 ^ d - 1) : 2048 ≤ d := by
  have h1 : 1 ≤ π0 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have h2 : ((π0 : ℕ) : ZMod 32768) ^ d = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (π0 ^ d) 1 32768).2 ((Nat.modEq_iff_dvd' h1).2 h).symm
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : orderOf ((π0 : ℕ) : ZMod 32768) = 2 ^ (10 + 1) :=
    orderOf_eq_prime_pow (by decide +kernel) (by decide +kernel)
  have h4 := orderOf_dvd_of_pow_eq_one h2
  rw [h3] at h4
  exact Nat.le_of_dvd hd h4

end Moulin.Engine.Tail
