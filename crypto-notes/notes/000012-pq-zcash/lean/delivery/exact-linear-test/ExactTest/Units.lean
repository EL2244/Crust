import ExactTest.Digits
import ExactTest.Rings

/-! Invertibility of Φ_γ, from the factorisation of Z^k + 1 modulo p. -/
open Finset Polynomial
open scoped Classical
namespace ExactLinearTest

section Form
variable {A B : Type*} [CommRing A] [CommRing B] {k m : ℕ}

theorem sh_add (c : A) (v w : Fin k → A) : sh c (v + w) = sh c v + sh c w := by
  cases k with
  | zero => rfl
  | succ n => funext i; cases i using Fin.cases <;> simp [sh, Fin.init, mul_add]

theorem sh_smul (c a : A) (v : Fin k → A) : sh c (a • v) = a • sh c v := by
  cases k with
  | zero => rfl
  | succ n => funext i; cases i using Fin.cases <;> simp [sh, Fin.init, mul_left_comm]

theorem sh_map (φ : A →+* B) (v : Fin k → A) : φ ∘ sh (-1) v = sh (-1) (φ ∘ v) := by
  cases k with
  | zero => rfl
  | succ n => funext i; cases i using Fin.cases <;> simp [sh, Fin.init]

theorem shi_add (c : A) (j : ℕ) (v w : Fin k → A) :
    (sh c)^[j] (v + w) = (sh c)^[j] v + (sh c)^[j] w := by
  induction j generalizing v w with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, sh_add, ih]

theorem shi_smul (c a : A) (j : ℕ) (v : Fin k → A) : (sh c)^[j] (a • v) = a • (sh c)^[j] v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, sh_smul, ih]

theorem shi_map (φ : A →+* B) (j : ℕ) (v : Fin k → A) (i : Fin k) :
    φ ((sh (-1))^[j] v i) = (sh (-1))^[j] (φ ∘ v) i := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, ← sh_map, ih]

/-- A map applied to every coefficient of a pair. -/
def Pair.map {A B : Type*} {j : ℕ} (φ : A → B) (g : Pair A j) : Pair B j := (φ ∘ g.1, φ ∘ g.2)

theorem Mv_map (φ : A →+* B) (g : Pair A k) (h : Pair A m) (i : Fin k) :
    φ (Mv g h i) = Mv (g.map φ) (h.map φ) i := by
  simp only [Mv, Pair.map, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add,
    map_sum, map_mul, shi_map, Function.comp_apply]

theorem Mv_add_left (g g' : Pair A k) (h : Pair A m) : Mv (g + g') h = Mv g h + Mv g' h := by
  simp only [Mv, Prod.fst_add, Prod.snd_add, shi_add, smul_add, sum_add_distrib]; abel

theorem Mv_smul_left (a : A) (g : Pair A k) (h : Pair A m) : Mv (a • g) h = a • Mv g h := by
  simp only [Mv, Prod.smul_fst, Prod.smul_snd, shi_smul, smul_add, smul_sum, smul_comm a]

/-- Φ_γ as a linear map of h. -/
def ML (g : Pair A k) (m : ℕ) : Pair A m →ₗ[A] (Fin k → A) where
  toFun := Mv g
  map_add' h h' := by
    simp only [Mv, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]; abel
  map_smul' a h := by
    simp only [Mv, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_assoc, smul_add, smul_sum,
      RingHom.id_apply]
end Form

/-- The image of a uniform value under a surjective homomorphism is uniform. -/
theorem card_fiber {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Fintype G] [Fintype V]
    (f : G →+ V) (hf : Function.Surjective f) (v : V) :
    #{g | f g = v} * Fintype.card V = Fintype.card G := by
  rw [← Finset.card_univ (α := G), card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp),
    sum_congr rfl (fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf v))]
  simp [mul_comm]

/-- The premises on (p, k), with m = k/2; primality of p is the Fact instance. -/
structure Par (p k m : ℕ) : Prop where
  h8 : p % 8 = 5
  pow : ∃ a, k = 2 ^ (a + 1) ∧ m = 2 ^ a

variable {p k m : ℕ}

theorem Par.two_mul (P : Par p k m) : k = m + m := by
  obtain ⟨a, rfl, rfl⟩ := P.pow; ring
theorem Par.m_pos (P : Par p k m) : 0 < m := by
  obtain ⟨a, -, rfl⟩ := P.pow; positivity
theorem Par.k_pos (P : Par p k m) : 0 < k := by
  have := P.two_mul; have := P.m_pos; omega
theorem Par.five_le (P : Par p k m) : 5 ≤ p := by have := P.h8; omega

variable [Fact p.Prime]

/-- Every irreducible factor of Z^k + 1 modulo p has degree k/2. -/
theorem factor_degree (P : Par p k m) (f : (ZMod p)[X]) (hf : Irreducible f)
    (hd : f ∣ X ^ k + 1) : f.natDegree = m := by
  obtain ⟨h8, a, rfl, rfl⟩ := P
  have hcy : cyclotomic (2 ^ (a + 1 + 1)) (ZMod p) = X ^ 2 ^ (a + 1) + 1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [Finset.sum_range_succ, add_comm]
  have hn : p.Coprime (2 ^ (a + 1 + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).mpr (by omega))
  have hK : Fintype.card (ZMod p) = p ^ 1 := by simp
  rw [natDegree_of_dvd_cyclotomic_of_irreducible hK hn (hcy ▸ hd) hf, ← orderOf_units,
    ZMod.coe_unitOfCoprime, ← ZMod.orderOf_one_add_four_mul (2 * ((p / 8 : ℕ) : ℤ) + 1) ⟨_, rfl⟩ a]
  congr 1
  have : p ^ 1 = 1 + 4 * (2 * (p / 8) + 1) := by rw [pow_one]; omega
  rw [this]
  generalize p / 8 = c
  push_cast; rfl

theorem poly_monic (hk : 0 < k) : (X ^ k + 1 : (ZMod p)[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ZMod p) hk.ne'

/-- Z^k + 1 has two irreducible factors of degree k/2 modulo p (after 2017/523). -/
theorem two_factors (P : Par p k m) : ∃ f g : (ZMod p)[X], Irreducible f ∧ Irreducible g ∧
    f.natDegree = m ∧ g.natDegree = m ∧ X ^ k + 1 = f * g := by
  have hd : (X ^ k + 1 : (ZMod p)[X]).natDegree = k := by
    simp
  have h2 := P.two_mul
  have hm := P.m_pos
  obtain ⟨f, hf, g, hg⟩ := exists_irreducible_of_natDegree_pos (f := (X ^ k + 1 : (ZMod p)[X])) (by omega)
  have h0 : f * g ≠ 0 := hg ▸ (poly_monic P.k_pos).ne_zero
  have df := factor_degree P f hf ⟨g, hg⟩
  have dg : g.natDegree = m := by
    rw [hg, natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hd; omega
  obtain ⟨g', hg', hdv⟩ := exists_irreducible_of_natDegree_pos (f := g) (by omega)
  have dg' := factor_degree P g' hg' (hg ▸ hdv.mul_left f)
  exact ⟨f, g, hf, (associated_of_dvd_of_natDegree_le hdv (right_ne_zero_of_mul h0)
    (by omega)).irreducible hg', df, dg, hg⟩

/-- A nonzero polynomial of degree below k/2 is a unit of R_k/p. -/
theorem unit_of_lt (P : Par p k m) (g : (ZMod p)[X]) (h0 : g ≠ 0) (hd : g.natDegree < m) :
    IsUnit (AdjoinRoot.mk (X ^ k + 1) g) := by
  obtain ⟨a, b, hab⟩ : IsCoprime g (X ^ k + 1) :=
    isCoprime_of_irreducible_dvd (fun h => h0 h.1) fun z hz hg hf => by
      have := natDegree_le_of_dvd hg h0
      have := factor_degree P z hz hf
      omega
  have := congrArg (AdjoinRoot.mk (X ^ k + 1 : (ZMod p)[X])) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at this
  exact IsUnit.of_mul_eq_one_right _ this

theorem vec_unit (P : Par p k m) (h : Fin m → ZMod p) (h0 : h ≠ 0) : IsUnit (vec k h) := by
  have e : vec k h = AdjoinRoot.mk (X ^ k + 1) (∑ i : Fin m, C (h i) * X ^ (i : ℕ)) := by
    simp [vec, asm, map_sum]
  have hne : (∑ i : Fin m, C (h i) * X ^ (i : ℕ) : (ZMod p)[X]) ≠ 0 := by
    intro hz
    apply h0
    funext j
    have := congrArg (fun f => coeff f j) hz
    simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this
  rw [e]
  exact unit_of_lt P _ hne ((natDegree_lt_iff_degree_lt hne).mpr (degree_sum_fin_lt h))

theorem Mv_surj (P : Par p k m) (η : Pair (ZMod p) m) (hη : η ≠ 0) :
    Function.Surjective fun γ : Pair (ZMod p) k => Mv γ η := by
  intro v
  have hb := vec_bij (A := ZMod p) P.k_pos
  have z : vec k (0 : Fin k → ZMod p) = 0 := by simp [vec, asm]
  by_cases h1 : η.1 = 0
  · have h2 : η.2 ≠ 0 := fun h2 => hη (Prod.ext h1 h2)
    have hZ : IsUnit (Zr (ZMod p) k) := by
      rw [← isUnit_pow_iff P.k_pos.ne', Zr_pow]; simp
    obtain ⟨u, hu⟩ := (hZ.mul (vec_unit P _ h2)).exists_right_inv
    obtain ⟨g, hg⟩ := hb.2 (u * vec k v)
    exact ⟨(0, g), hb.1 (by simp only [vec_Mv, z, hg, ← mul_assoc, hu]; simp)⟩
  · obtain ⟨u, hu⟩ := (vec_unit P _ h1).exists_right_inv
    obtain ⟨g, hg⟩ := hb.2 (u * vec k v)
    exact ⟨(g, 0), hb.1 (by simp only [vec_Mv, z, hg, ← mul_assoc, hu]; simp)⟩

theorem card_Mv (P : Par p k m) (η : Pair (ZMod p) m) (hη : η ≠ 0) (v : Fin k → ZMod p) :
    #{γ : Pair (ZMod p) k | Mv γ η = v} = p ^ k := by
  have h := card_fiber (AddMonoidHom.mk' (fun γ : Pair (ZMod p) k => Mv γ η)
    fun a b => Mv_add_left a b η) (Mv_surj P η hη) v
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    AddMonoidHom.mk'_apply] at h
  have h5 := P.five_le
  convert Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- **Uniformity.** For η ≠ 0 and uniform γ, Φ_γ(η) is uniform. -/
theorem form_uniform (P : Par p k m) (η : Pair (ZMod p) m) (hη : η ≠ 0) (v : Fin k → ZMod p) :
    prob (fun γ : Pair (ZMod p) k => Mv γ η = v) = 1 / (p : ℚ) ^ k := by
  have h := card_Mv P η hη v
  have h5 : (0 : ℚ) < p := by have := P.five_le; positivity
  have h' : ((#{γ : Pair (ZMod p) k | Mv γ η = v} : ℕ) : ℚ) = (p : ℚ) ^ k := by exact_mod_cast h
  rw [prob_eq, h']; simp [ZMod.card]

/-- Φ_γ is invertible. -/
def Reg (m : ℕ) (γ : Pair (ZMod p) k) : Prop :=
  Function.Bijective (Mv γ : Pair (ZMod p) m → Fin k → ZMod p)

theorem card_sing (P : Par p k m) :
    #{γ : Pair (ZMod p) k | ¬Reg m γ} * (p - 1) ≤ (p ^ k - 1) * p ^ k := by
  have hc : Fintype.card (Pair (ZMod p) m) = p ^ k := by
    simp [ZMod.card, P.two_mul, pow_add]
  have ht : #((univ : Finset (Pair (ZMod p) m)).erase 0) = p ^ k - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, hc]
  rw [← ht]
  refine card_mul_le_card_mul (fun γ η => Mv γ η = 0) ?_ ?_
  · intro γ hγ
    simp only [mem_filter, mem_univ, true_and, Reg, Fintype.bijective_iff_injective_and_card] at hγ
    have hi : ¬Function.Injective (ML γ m) := fun hi => hγ ⟨hi, by simp [hc, ZMod.card]⟩
    rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨η, h0, hη⟩ := hi
    have : p - 1 = #((univ : Finset (ZMod p)).erase 0) := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [this]
    refine card_le_card_of_injOn (fun c => c • η) ?_ ((smul_left_injective _ hη).injOn)
    intro c hc
    have hc0 : c ≠ 0 := by simpa using hc
    have : ML γ m (c • η) = 0 := by rw [map_smul, h0, smul_zero]
    simp only [coe_bipartiteAbove, mem_erase, mem_univ, and_true, Set.mem_ofPred_eq]
    exact ⟨smul_ne_zero hc0 hη, this⟩
  · intro η hη
    rw [← card_Mv P η (ne_of_mem_erase hη) 0]
    exact card_le_card fun γ hγ => by simpa using (mem_bipartiteBelow _).mp hγ |>.2

theorem card_sing' (P : Par p k m) :
    (#{γ : Pair (ZMod p) k | ¬Reg m γ} : ℚ) * (p - 1) < (p : ℚ) ^ k * p ^ k := by
  have h := card_sing P
  have h5 := P.five_le
  have h1 : 0 < p ^ k := by positivity
  have h2 : (p ^ k - 1) * p ^ k < p ^ k * p ^ k := Nat.mul_lt_mul_of_pos_right (by omega) h1
  have h3 := h.trans_lt h2
  have : ((p - 1 : ℕ) : ℚ) = p - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [← this]; exact_mod_cast h3

/-- **Singularity.** Φ_γ is singular with probability below 1/(p-1). -/
theorem form_singular (P : Par p k m) :
    prob (fun γ : Pair (ZMod p) k => ¬Reg m γ) < 1 / ((p : ℚ) - 1) := by
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast P.five_le
  have h := card_sing' P
  unfold prob
  rw [div_lt_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by linarith)]
  simpa [ZMod.card] using h

theorem card_reg (P : Par p k m) :
    (p : ℚ) ^ k * p ^ k * (p - 2) < #{γ : Pair (ZMod p) k | Reg m γ} * ((p : ℚ) - 1) := by
  have h := card_sing' P
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Pair (ZMod p) k))) (Reg m)
  have h2 : (#{γ : Pair (ZMod p) k | Reg m γ} : ℚ) + #{γ : Pair (ZMod p) k | ¬Reg m γ}
      = (p : ℚ) ^ k * p ^ k := by
    rw [← Nat.cast_add, h1]; simp [ZMod.card]
  have h3 : (#{γ : Pair (ZMod p) k | Reg m γ} : ℚ)
      = (p : ℚ) ^ k * p ^ k - #{γ : Pair (ZMod p) k | ¬Reg m γ} := by linarith
  rw [h3]; linarith

end ExactLinearTest
