import Aggregate.Outer.Statement.Opening
/-! # The basis of the code as polynomials

This module defines the polynomials s_b and bas_j of section 4 of specs/aggregate-proof-system.md, where s_0 = X,
s_(b+1) = s_b^2 + s_b, and bas_j is the product of s_b over the set bits of j. Each bas_j is monic of degree j, so
these polynomials form a basis of the polynomials over a field, and `coord` reads a coefficient in that basis. It also
defines the polynomials whose values are Enc(a) and Over, and it proves how these evaluate, how their coordinates read
back, and how s_b, bas_j, coordinates and Enc behave under a field map. -/

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

variable {E : Type} [Field E]

/-- The polynomial s_b over the field `E`, with s_0 = X and s_(b+1) = s_b^2 + s_b. It is monic of degree 2^b. -/
noncomputable def sbP (E : Type) [Field E] : ℕ → E[X]
  | 0 => X
  | b + 1 => sbP E b ^ 2 + sbP E b

/-- The polynomial bas_j over the field `E`, the product of s_b over the set bits b of `j`. It is monic of degree `j`. -/
noncomputable def basP (E : Type) [Field E] (j : ℕ) : E[X] := (j.bitIndices.map (sbP E)).prod

theorem sbP_monic (b : ℕ) : (sbP E b).Monic ∧ (sbP E b).natDegree = 2 ^ b := by
  induction b with
  | zero => simp [sbP, monic_X]
  | succ b ih =>
    have hd : (sbP E b ^ 2).natDegree = 2 ^ (b + 1) := by rw [ih.1.natDegree_pow, ih.2]; ring
    have hlt : (sbP E b).natDegree < (sbP E b ^ 2).natDegree := by
      rw [hd, ih.2]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree hlt),
      by rw [sbP, natDegree_add_eq_left_of_natDegree_lt hlt, hd]⟩

namespace OpBasis

theorem list_monic (l : List ℕ) :
    ((l.map (sbP E)).prod).Monic ∧ ((l.map (sbP E)).prod).natDegree = (l.map (2 ^ ·)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨(sbP_monic b).1.mul ih.1, by rw [(sbP_monic b).1.natDegree_mul ih.1, (sbP_monic b).2, ih.2]⟩

theorem prod_bitIndices {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∀ (n u : ℕ), u < 2 ^ n →
      (u.bitIndices.map g).prod = ∏ b ∈ range n, if u.testBit b then g b else 1 := by
  intro n
  induction n generalizing g with
  | zero =>
    intro u hu
    have : u = 0 := by simpa using hu
    subst this; simp
  | succ n ih =>
    intro u hu
    rw [prod_range_succ']
    have hu2 : u / 2 < 2 ^ n := by rw [pow_succ] at hu; omega
    have hshift : ∀ b, u.testBit (b + 1) = (u / 2).testBit b := fun b => by
      rw [Nat.testBit_div_two]
    simp only [hshift]
    rcases Nat.even_or_odd' u with ⟨m, rfl | rfl⟩
    · have hm : 2 * m / 2 = m := by omega
      rw [hm] at hu2 ⊢
      rw [Nat.bitIndices_two_mul, List.map_map]
      have h0 : (2 * m).testBit 0 = false := by simp [Nat.testBit_zero]
      rw [h0]
      simpa using ih (g ∘ fun x => x + 1) m hu2
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm] at hu2 ⊢
      rw [Nat.bitIndices_two_mul_add_one, List.map_cons, List.prod_cons, List.map_map]
      have h0 : (2 * m + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      rw [h0, ih (g ∘ fun x => x + 1) m hu2]
      simp [mul_comm]

theorem bit_sum (j : ℕ) : (j.bitIndices.map (2 ^ ·)).sum = j := Nat.sum_map_two_pow_bitIndices j

end OpBasis

theorem basP_monic (j : ℕ) : (basP E j).Monic ∧ (basP E j).natDegree = j := by
  have h := OpBasis.list_monic (E := E) j.bitIndices
  rw [OpBasis.bit_sum] at h
  exact h

/-- The sequence of polynomials bas_0, bas_1, ... over `E`, which has one element of each degree. It therefore gives a
basis of the polynomials over `E`. -/
noncomputable def basSeq (E : Type) [Field E] : Polynomial.Sequence E where
  elems' := basP E
  degree_eq' := fun j => by
    rw [Polynomial.degree_eq_natDegree (basP_monic j).1.ne_zero, (basP_monic j).2]

theorem OpBasis.basSeq_unit (i : ℕ) : IsUnit ((basSeq E) i).leadingCoeff := by
  have h : (basSeq E i).leadingCoeff = 1 := (basP_monic i).1
  rw [h]; exact isUnit_one

/-- The coefficient of bas_j in a polynomial, written in the basis `basSeq`. It is a linear form on the polynomials over
`E`. -/
noncomputable def coord (j : ℕ) : Module.Dual E E[X] :=
  ((basSeq E).basis fun i => by
    have h : (basSeq E i).leadingCoeff = 1 := (basP_monic i).1
    rw [h]; exact isUnit_one).coord j

/-- The polynomial `encP n a` is the sum over j < 2^n of `a j` times bas_j, where bas_j is the product of s_b over the set
bits b of j. Its value at cm(x) is the codeword Enc(a)(x) of section 4 of specs/aggregate-proof-system.md. Its degree
is below 2^n, since bas_j is monic of degree j. -/
noncomputable def encP (n : ℕ) (a : ℕ → E) : E[X] := ∑ j ∈ range (2 ^ n), C (a j) * basP E j

/-- The polynomial `overP n k o` is s_n times the sum over j < k of `o j` times bas_j. Its value at z is Over(s_0(z), ...,
s_n(z)) for the k coefficients `o`, as in the opening of section 7.3 of specs/aggregate-proof-system.md. For k at most
2^n it equals the sum of `o j` times bas_(2^n + j), so it holds the coefficients above the table. -/
noncomputable def overP (n k : ℕ) (o : ℕ → E) : E[X] :=
  sbP E n * ∑ j ∈ range k, C (o j) * basP E j

theorem eval_sbP (z : E) (b : ℕ) : (sbP E b).eval z = sb z b := by
  induction b with
  | zero => simp [sbP, sb]
  | succ b ih => simp [sbP, sb, ih]

theorem eval_basP (z : E) (j : ℕ) : (basP E j).eval z = bas z j := by
  rw [basP, eval_list_prod, List.map_map, bas]
  congr 1
  exact List.map_congr_left fun b _ => eval_sbP z b

theorem bas_eq_prod (z : E) {n u : ℕ} (hu : u < 2 ^ n) :
    bas z u = ∏ b ∈ range n, if u.testBit b then sb z b else 1 :=
  OpBasis.prod_bitIndices (sb z) n u hu

theorem OpBasis.basP_eq_prod {n u : ℕ} (hu : u < 2 ^ n) :
    basP E u = ∏ b ∈ range n, if u.testBit b then sbP E b else 1 :=
  OpBasis.prod_bitIndices (sbP E) n u hu

theorem basP_two_pow_add {n u : ℕ} (hu : u < 2 ^ n) : basP E (2 ^ n + u) = sbP E n * basP E u := by
  have h2 : 2 ^ n + u < 2 ^ (n + 1) := by rw [pow_succ]; omega
  rw [OpBasis.basP_eq_prod h2, prod_range_succ, OpBasis.basP_eq_prod hu, Nat.testBit_two_pow_add_eq,
    Nat.testBit_eq_false_of_lt hu, mul_comm]
  simp only [Bool.not_false, if_true]
  congr 1
  refine prod_congr rfl fun b hb => ?_
  rw [Nat.testBit_two_pow_add_gt (mem_range.1 hb)]

namespace OpBasis

theorem basis_apply (h) (i : ℕ) : (basSeq E).basis h i = basP E i := by
  simp [Polynomial.Sequence.basis]; rfl

theorem coord_eq (i : ℕ) (P : E[X]) :
    coord i P = ((basSeq E).basis OpBasis.basSeq_unit).repr P i := by
  rw [coord, Module.Basis.coord_apply]

theorem coord_C_mul (i : ℕ) (c : E) (P : E[X]) : coord i (C c * P) = c * coord i P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

end OpBasis

theorem coord_basP (i j : ℕ) : coord i (basP E j) = if i = j then 1 else 0 := by
  rw [OpBasis.coord_eq, ← OpBasis.basis_apply OpBasis.basSeq_unit j, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

namespace OpBasis

theorem coord_sum (m : ℕ) (c : ℕ → E) (i : ℕ) :
    coord i (∑ j ∈ range m, C (c j) * basP E j) = if i < m then c i else 0 := by
  rw [map_sum]
  simp only [coord_C_mul, coord_basP, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  simp [mem_range]

theorem mem_span (m : ℕ) : ∀ P : E[X], P.degree < m →
    ∃ c : ℕ → E, ∑ j ∈ range m, C (c j) * basP E j = P := by
  induction m with
  | zero =>
    intro P hP
    have : P = 0 := by
      rw [← Polynomial.degree_eq_bot]; simpa using hP
    exact ⟨0, by simp [this]⟩
  | succ m ih =>
    intro P hP
    by_cases hlt : P.degree < m
    · obtain ⟨c, hc⟩ := ih P hlt
      refine ⟨fun j => if j < m then c j else 0, ?_⟩
      rw [sum_range_succ]
      simp only [lt_irrefl, if_false, map_zero, zero_mul, add_zero]
      rw [← hc]
      exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
    · have hP0 : P ≠ 0 := by
        intro h; apply hlt; rw [h]; simp [Polynomial.degree_zero]
      have hdeg : P.degree = m := by
        have h1 : P.degree ≤ m := by
          rw [Polynomial.degree_le_iff_coeff_zero]
          intro k hk
          have hk' : m < k := by exact_mod_cast hk
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hP (by exact_mod_cast (show m + 1 ≤ k by omega)))
        exact le_antisymm h1 (not_lt.1 hlt)
      set a := P.leadingCoeff
      have ha : a ≠ 0 := leadingCoeff_ne_zero.2 hP0
      have hq : (C a * basP E m).degree = m := by
        rw [degree_C_mul ha, degree_eq_natDegree (basP_monic m).1.ne_zero, (basP_monic m).2]
      have hlc : (C a * basP E m).leadingCoeff = a := by
        rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 ha), (basP_monic m).1.leadingCoeff, mul_one]
      have hsub : (P - C a * basP E m).degree < m := by
        have := degree_sub_lt_left (hdeg.trans hq.symm) hP0 hlc.symm
        rwa [hdeg] at this
      obtain ⟨c, hc⟩ := ih _ hsub
      refine ⟨fun j => if j < m then c j else a, ?_⟩
      rw [sum_range_succ]
      simp only [lt_irrefl, if_false]
      have : ∑ j ∈ range m, C (if j < m then c j else a) * basP E j = ∑ j ∈ range m, C (c j) * basP E j :=
        sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
      rw [this, hc]; ring

end OpBasis

theorem sum_coord {P : E[X]} {m : ℕ} (h : P.natDegree < m) :
    ∑ j ∈ range m, C (coord j P) * basP E j = P := by
  have hdeg : P.degree < m := by
    by_cases hP : P = 0
    · rw [hP]; simp [Polynomial.degree_zero]
    · rw [degree_eq_natDegree hP]; exact_mod_cast h
  obtain ⟨c, hc⟩ := OpBasis.mem_span m P hdeg
  conv_rhs => rw [← hc]
  refine sum_congr rfl fun j hj => ?_
  rw [← hc, OpBasis.coord_sum, if_pos (mem_range.1 hj)]

theorem eval_encP (n : ℕ) (a : ℕ → E) (z : E) : (encP n a).eval z = enc n a z := by
  simp [encP, enc, eval_finsetSum, eval_basP]

theorem eval_overP (n k : ℕ) (o : ℕ → E) (z : E) : (overP n k o).eval z = above n k o z := by
  simp [overP, above, eval_finsetSum, eval_basP, eval_sbP]

namespace OpBasis

theorem overP_eq {n k : ℕ} (hk : k ≤ 2 ^ n) (o : ℕ → E) :
    overP n k o = ∑ j ∈ range k, C (o j) * basP E (2 ^ n + j) := by
  rw [overP, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [basP_two_pow_add (lt_of_lt_of_le (mem_range.1 hj) hk)]; ring

end OpBasis

theorem natDegree_encP_add_overP {n k : ℕ} (hk : k ≤ 2 ^ n) (a o : ℕ → E) :
    (encP n a + overP n k o).natDegree ≤ 2 ^ n - 1 + k := by
  have hpos : 0 < 2 ^ n := by positivity
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(basP_monic j).2]; have := mem_range.1 hj; omega
  · rw [OpBasis.overP_eq hk]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(basP_monic _).2]; have := mem_range.1 hj; omega

theorem coord_encP_add_overP {n k j : ℕ} (hk : k ≤ 2 ^ n) (hj : j < 2 ^ n) (a o : ℕ → E) :
    coord j (encP n a + overP n k o) = a j := by
  have hsum : encP n a + overP n k o =
      ∑ i ∈ range (2 ^ n + k), C (if i < 2 ^ n then a i else o (i - 2 ^ n)) * basP E i := by
    rw [sum_range_add, encP, OpBasis.overP_eq hk]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]
    · exact sum_congr rfl fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [hsum, OpBasis.coord_sum, if_pos (by omega), if_pos hj]

theorem eq_encP_add_overP {n k : ℕ} (hk : k ≤ 2 ^ n) {P : E[X]}
    (hP : P.natDegree ≤ 2 ^ n - 1 + k) :
    P = encP n (fun j => coord j P) + overP n k (fun u => coord (2 ^ n + u) P) := by
  have hpos : 0 < 2 ^ n := by positivity
  have h := sum_coord (P := P) (m := 2 ^ n + k) (by omega)
  rw [sum_range_add] at h
  rw [encP, OpBasis.overP_eq hk]
  exact h.symm

section Map
variable {K : Type} [Field K] (φ : K →+* E)

theorem OpBasis.sbP_map (b : ℕ) : (sbP K b).map φ = sbP E b := by
  induction b with
  | zero => simp [sbP]
  | succ b ih => simp [sbP, Polynomial.map_pow, ih]

theorem basP_map (j : ℕ) : (basP K j).map φ = basP E j := by
  rw [basP, Polynomial.map_list_prod, List.map_map, basP]
  congr 1
  exact List.map_congr_left fun b _ => OpBasis.sbP_map φ b

theorem coord_map (j : ℕ) (P : K[X]) : coord j (P.map φ) = φ (coord j P) := by
  set m := P.natDegree + 1
  have hP := sum_coord (P := P) (m := m) (by omega)
  have hPm : P.map φ = ∑ i ∈ range m, C (φ (coord i P)) * basP E i := by
    conv_lhs => rw [← hP]
    rw [Polynomial.map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, map_C, basP_map]
  have hc : coord j P = if j < m then coord j P else 0 := by
    conv_lhs => rw [← hP]
    rw [OpBasis.coord_sum]
  rw [hPm, OpBasis.coord_sum]
  split_ifs with h
  · rfl
  · rw [if_neg h] at hc; rw [hc, map_zero]

theorem OpBasis.sb_map (z : K) (b : ℕ) : sb (φ z) b = φ (sb z b) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [sb, ih]

theorem OpBasis.bas_map (z : K) (j : ℕ) : bas (φ z) j = φ (bas z j) := by
  rw [bas, bas, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun b _ => OpBasis.sb_map φ z b

theorem enc_map (n : ℕ) (a : ℕ → K) (z : K) : enc n (fun j => φ (a j)) (φ z) = φ (enc n a z) := by
  simp [enc, map_sum, OpBasis.bas_map]

end Map

end Aggregate.Iop
