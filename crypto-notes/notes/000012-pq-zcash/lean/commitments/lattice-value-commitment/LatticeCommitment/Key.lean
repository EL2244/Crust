import LatticeCommitment.ModuleUnits
import LatticeCommitment.Balance

/-! The ring, the key and the map K of Section A, and universality (Lemma 2). -/
open Finset BigOperators Polynomial FiniteLaw

namespace LatticeCommitment

open Classical in
/-- The probability of an event over a uniform point of a finite type. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := 𝔼 ω, if P ω then 1 else 0

/-- A vector of bits, read as a vector of integers. -/
def bits {ι : Type*} (r : ι → Fin 2) : ι → ℤ := fun c => (r c : ℕ)

variable (q : ℕ) [Fact q.Prime]

/-- R_q = Z_q[Y]/(Y^64+1). -/
abbrev Rq := AdjoinRoot (X ^ 64 + 1 : (ZMod q)[X])

theorem monic64 : (X ^ 64 + 1 : (ZMod q)[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ZMod q) (n := 64) (by norm_num)

noncomputable instance : Fintype (Rq q) :=
  have : Module.Finite (ZMod q) (Rq q) := (AdjoinRoot.powerBasis' (monic64 q)).finite
  have : Finite (Rq q) := Module.finite_of_finite (ZMod q)
  Fintype.ofFinite _

variable {q}

/-- The ring element with the given coefficients. -/
noncomputable def ofCoeffs (v : Fin 64 → ZMod q) : Rq q := AdjoinRoot.mk _ (∑ j : Fin 64, monomial j (v j))

/-- The coefficients of a ring element, reduced modulo Y^64+1. -/
noncomputable def coeffs (z : Rq q) (j : Fin 64) : ZMod q := (AdjoinRoot.modByMonicHom (monic64 q) z).coeff j

/-- Keys: matrices over R_q with κ+1 rows and n = m/64 columns. -/
abbrev Key (q κ n : ℕ) [Fact q.Prime] := Fin (κ + 1) → Fin n → Rq q

/-- The m = 64 n positions of r. -/
abbrev Pos (n : ℕ) := Fin n × Fin 64

/-- The top block of a commitment, with 64 κ entries. -/
abbrev Top (q κ : ℕ) := Fin κ → Fin 64 → ZMod q

variable {κ n : ℕ}

/-- Row i of the product of the key with r. -/
noncomputable def row (Kh : Key q κ n) (r : Pos n → ℤ) (i : Fin (κ + 1)) : Rq q :=
  ∑ c, Kh i c * ofCoeffs fun j => r (c, j)

/-- All coefficients of the first κ rows, and the first four of the last row. -/
noncomputable def proj (z : Fin (κ + 1) → Rq q) : Out (Top q κ) q :=
  (fun i => coeffs (z i.castSucc), fun j => coeffs (z (Fin.last κ)) (j.castLE (by norm_num)))

theorem ofCoeffs_add (v w : Fin 64 → ZMod q) : ofCoeffs (v + w) = ofCoeffs v + ofCoeffs w := by
  simp [ofCoeffs, sum_add_distrib]

theorem coeffs_add (a b : Rq q) : coeffs (a + b) = coeffs a + coeffs b := by
  funext j; simp [coeffs]

theorem proj_add (a b : Fin (κ + 1) → Rq q) : proj (a + b) = proj a + proj b := by
  ext <;> simp [proj, coeffs_add]

theorem row_add (Kh : Key q κ n) (r s : Pos n → ℤ) : row Kh (r + s) = row Kh r + row Kh s := by
  funext i
  simp only [row, Pi.add_apply, Int.cast_add, ← sum_add_distrib, ← mul_add, ← ofCoeffs_add]
  rfl

/-- The map K : r ↦ (Ar, Br) that a key defines. -/
noncomputable def keyMap (Kh : Key q κ n) : (Pos n → ℤ) →+ Out (Top q κ) q :=
  AddMonoidHom.mk' (fun r => proj (row Kh r)) fun r s => by rw [row_add, proj_add]

theorem coeff_sum_monomial {R : Type*} [Semiring R] (v : Fin 64 → R) (j : ℕ) :
    (∑ i : Fin 64, monomial i (v i)).coeff j = if h : j < 64 then v ⟨j, h⟩ else 0 := by
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      rw [coeff_monomial, if_neg fun e => hb (Fin.ext e)]) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by rw [coeff_monomial, if_neg fun e : (b : ℕ) = j => h (e ▸ b.2)]

theorem coeffs_ofCoeffs (v : Fin 64 → ZMod q) : coeffs (ofCoeffs v) = v := by
  funext j
  rw [coeffs, ofCoeffs, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic64 q)).2, coeff_sum_monomial,
    dif_pos j.2]
  have : (X ^ 64 + 1 : (ZMod q)[X]).degree = (64 : ℕ) := by
    simpa using degree_X_pow_add_C (n := 64) (by norm_num) (1 : ZMod q)
  rw [this, degree_lt_iff_coeff_zero]
  exact fun m hm => by rw [coeff_sum_monomial, dif_neg (not_lt.2 hm)]

theorem proj_surjective : Function.Surjective (proj : (Fin (κ + 1) → Rq q) → _) := by
  rintro ⟨a, b⟩
  refine ⟨Fin.lastCases (ofCoeffs fun j => if h : (j : ℕ) < 4 then b ⟨j, h⟩ else 0) fun i => ofCoeffs (a i), ?_⟩
  ext <;> simp [proj, coeffs_ofCoeffs]

theorem ternary_isUnit (hq : q % 8 = 5) {e : Fin 64 → ℤ} (h0 : e ≠ 0) (h1 : Bdd 1 e) :
    IsUnit (ofCoeffs (q := q) fun j => e j) := by
  have := short_isUnit hq 5 (∑ i : Fin 64, monomial i (e i)) (fun h => h0 (funext fun j => by
      have := congrArg (coeff · j) h
      simpa only [coeff_sum_monomial, j.2, dite_true, coeff_zero, Pi.zero_apply] using this))
    (fun j hj => by rw [coeff_sum_monomial, dif_neg (by omega)])
    (fun j => by
      have : (5 : ℤ) ≤ q := by omega
      rw [coeff_sum_monomial]; split_ifs with h
      · have := abs_le.1 (h1 ⟨j, h⟩); nlinarith
      · omega)
  simpa [ofCoeffs, Polynomial.map_sum] using this

/-- For a nonzero vector δ with entries in {-1, 0, 1}, Kδ is uniform when the key is. -/
theorem keyMap_isUnif (hq : q % 8 = 5) {δ : Pos n → ℤ} (h0 : δ ≠ 0) (h1 : Bdd 1 δ) :
    IsUnif fun Kh : Key q κ n => keyMap Kh δ := by
  classical
  obtain ⟨⟨c, j⟩, hc⟩ := Function.ne_iff.1 h0
  obtain ⟨u, hu⟩ := ternary_isUnit hq (e := fun j => δ (c, j)) (fun h => hc (congrFun h j)) fun j => h1 _
  refine IsUnif.of_surjective_hom (AddMonoidHom.mk' (fun Kh : Key q κ n => proj (row Kh δ)) fun a b => ?_) fun v => ?_
  · rw [← proj_add]; congr 1; funext i; simp [row, add_mul, sum_add_distrib]
  · obtain ⟨z, rfl⟩ := proj_surjective v
    refine ⟨fun i => Pi.single c (z i * ↑u⁻¹), congrArg proj (funext fun i => ?_)⟩
    rw [row, Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, ← hu]
    simp

theorem bits_sub {ι : Type*} {r r' : ι → Fin 2} (h : r ≠ r') : bits r - bits r' ≠ 0 ∧ Bdd 1 (bits r - bits r') := by
  refine ⟨fun e => h (funext fun c => Fin.ext ?_), fun c => ?_⟩
  · have := congrFun e c; simp only [bits, Pi.sub_apply, Pi.zero_apply] at this; omega
  · have := (r c).2; have := (r' c).2; simp only [bits, Pi.sub_apply, abs_le]; omega

theorem IsUnif.prob_zero {Ω V : Type*} [Fintype Ω] [Fintype V] [Zero V] {f : Ω → V} (h : IsUnif f) :
    prob (fun ω => f ω = 0) = 1 / Fintype.card V := by
  classical
  have := h fun v => if v = 0 then 1 else 0
  rw [expect_eq (Ω := V)] at this
  simpa [prob] using this

theorem card_out : (Fintype.card (Out (Top q κ) q) : ℝ) = q ^ (64 * κ + 4) := by
  simp [pow_add, ← pow_mul]

/-- **Lemma 2.** For distinct bit vectors and a uniform key, Pr[Kr = Kr'] = q^(-ℓ) with ℓ = 64κ + 4. -/
theorem universal (hq : q % 8 = 5) {r r' : Pos n → Fin 2} (h : r ≠ r') :
    prob (fun Kh : Key q κ n => keyMap Kh (bits r) = keyMap Kh (bits r')) = 1 / (q : ℝ) ^ (64 * κ + 4) := by
  rw [← card_out, ← IsUnif.prob_zero (keyMap_isUnif hq (bits_sub h).1 (bits_sub h).2)]
  simp only [map_sub, sub_eq_zero]

/-- Lemma 2 for a uniform matrix over Z_q with ℓ rows, as in the commitments of Section H that do not add. -/
theorem universal_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ℕ} {r r' : ι → Fin 2} (h : r ≠ r') :
    prob (fun M : Fin l → ι → ZMod q => (fun i => ∑ c, M i c * bits r c) = fun i => ∑ c, M i c * bits r' c)
      = 1 / (q : ℝ) ^ l := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (bits_sub h).1
  have h1 := abs_le.1 ((bits_sub h).2 c)
  have hu : (((bits r - bits r') c : ℤ) : ZMod q) * ((bits r - bits r') c : ℤ) = 1 := by
    rcases (show (bits r - bits r') c = 1 ∨ (bits r - bits r') c = -1 by
      simp only [Pi.zero_apply] at hc; omega) with e | e <;> simp [e]
  have := IsUnif.prob_zero (IsUnif.of_surjective_hom (AddMonoidHom.mk'
    (fun (M : Fin l → ι → ZMod q) i => ∑ c, M i c * ((bits r - bits r') c : ℤ))
    fun a b => by funext i; simp [add_mul, sum_add_distrib]) fun v =>
      ⟨fun i => Pi.single c (v i * ((bits r - bits r') c : ℤ)), funext fun i => by
        simp only [AddMonoidHom.mk'_apply]
        rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, mul_assoc, hu, mul_one]⟩)
  simpa [funext_iff, mul_sub, sub_eq_zero] using this

#print axioms universal
#print axioms universal_matrix
end LatticeCommitment
