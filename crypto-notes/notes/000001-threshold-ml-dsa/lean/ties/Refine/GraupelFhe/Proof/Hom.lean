import Refine.GraupelFhe.Proof.Tables
import Fips204.Proof.Transform
/-! # Values at roots of unity respect sums and products, and fix an element -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

variable {p : ℕ} [Fact p.Prime] {x z u : ZMod p}

/-- Integer coefficient k of an element of RingOk, or 0 past the last one. -/
def digit (y : RingOk) (k : ℕ) : ℤ := if h : k < 15360 then RingOk.bas.repr y ⟨k, h⟩ else 0
theorem element_repr (y : RingOk) : RingOk.element (fun k => RingOk.bas.repr y k) = y := by
  rw [← RingOk.elementL_apply, RingOk.elementL]
  exact RingOk.bas.equivFun.symm_apply_apply y
theorem digit_element (v : Coefficients) (k : Fin 15360) : digit (RingOk.element v) k = v k := by
  rw [digit, dif_pos k.isLt, ← RingOk.elementL_apply, RingOk.elementL, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]
/-- The value at primitive roots of the orders 512, 7 and 11 is a ring homomorphism. -/
theorem exists_ev (hx : IsPrimitiveRoot x 512) (hz : IsPrimitiveRoot z 7) (hu : IsPrimitiveRoot u 11) :
    ∃ ev : RingOk →+* ZMod p, ev RingOk.X = x ∧ ∀ y, ev y = valueAt x z u fun k => (digit y k : ZMod p) := by
  have hr : Polynomial.aeval (x * z * u) (minpoly ℤ RingOk.power.gen) = 0 := by
    rw [RingOk.minpoly_gen, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact (prim_three hx hz hu).isRoot_cyclotomic (by norm_num)
  let f := RingOk.power.lift _ hr
  have hg : f RingOk.gen = x * z * u := by rw [← RingOk.power_gen]; exact RingOk.power.lift_gen _ hr
  obtain ⟨a1, a2, a3⟩ := three_pow hx.pow_eq_one hz.pow_eq_one hu.pow_eq_one
  have e1 : f RingOk.X = x := by rw [← RingOk.gen_pow.1, map_pow, hg, a1]
  have e2 : f RingOk.zeta7 = z := by rw [← RingOk.gen_pow.2.1, map_pow, hg, a2]
  have e3 : f RingOk.zeta11 = u := by rw [← RingOk.gen_pow.2.2, map_pow, hg, a3]
  refine ⟨f.toRingHom, e1, fun y => ?_⟩
  show f y = _
  conv_lhs => rw [← element_repr y]
  rw [RingOk.element, map_sum, valueAt, show 60 * 256 = 15360 from rfl, Finset.sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [map_zsmul, RingOk.basis, map_mul, map_mul, map_pow, map_pow, map_pow, e1, e2, e3, digit, dif_pos k.isLt, zsmul_eq_mul]
theorem coefficients_symm (c : Common.Vec 60 ZQ) : coefficients.symm c = RQ.ofCoefficients c := by
  rw [coefficients, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply, coefficientElement_eq]
/-- The coefficients of a class modulo Q are those of each element of the class. -/
theorem coefficient_mk (y : RingOk) (k : ℕ) : coefficient (Ideal.Quotient.mk _ y) k = (digit y k : ZQ) := by
  have h : (Ideal.Quotient.mk _ y : RQ) = coefficients.symm fun k => ((RingOk.bas.repr y k : ℤ) : ZQ) := by
    rw [coefficients_symm]
    exact ((ofCoefficients_cast _).trans (by rw [ringElement, element_repr])).symm
  rw [coefficient, digit, h, LinearEquiv.apply_symm_apply]
  split_ifs
  · rfl
  · simp
theorem valueAt_congr {S : Type} [CommRing S] {x z u : S} {c c' : ℕ → S} (h : ∀ k < 15360, c k = c' k) :
    valueAt x z u c = valueAt x z u c' :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
/-- The residues of the coefficients modulo prime i. -/
def limbOf (i : ℕ) (y : RQ) (k : ℕ) : ZMod (prime i) := ((coefficient y k).val : ℕ)
theorem prime_dvd_Q {i : ℕ} (hi : i < 6) : prime i ∣ Q := by
  rw [show i = (⟨i, hi⟩ : Fin 6).val from rfl, prime_primes]
  exact dvd_prod_of_mem _ (mem_univ _)
/-- The reduction from Q to prime i. -/
def down (i : ℕ) (hi : i < 6) : ZQ →+* ZMod (prime i) := ZMod.castHom (prime_dvd_Q hi) _
theorem down_val {i : ℕ} (hi : i < 6) (a : ZQ) : ((a.val : ℕ) : ZMod (prime i)) = down i hi a := by
  rw [down, ZMod.castHom_apply, ZMod.cast_eq_val]
theorem root_odd {S : Type} [CommRing S] {ψ : S} (h : IsPrimitiveRoot ψ 512) (j : ℕ) :
    IsPrimitiveRoot (Digest.Transform.root ψ j) 512 :=
  h.pow_of_coprime _ (by rw [show 512 = 2 ^ 9 from rfl]; exact Nat.Coprime.pow_right _ (by simp))
theorem common_roots {i : ℕ} (hi : i < 8) : IsPrimitiveRoot (root i ^ 385) 512 ∧ IsPrimitiveRoot (root i ^ 28160) 7 ∧
    IsPrimitiveRoot (root i ^ 17920) 11 :=
  ⟨(root_primitive i hi).pow (by norm_num) (by norm_num), (root_primitive i hi).pow (by norm_num) (by norm_num),
    (root_primitive i hi).pow (by norm_num) (by norm_num)⟩
theorem neg_one_of_primitive {ψ : ZMod p} (h : IsPrimitiveRoot ψ 512) : ψ ^ 256 = -1 :=
  (h.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
/-- Each slot modulo a prime of Q is a ring homomorphism on RQ. -/
theorem exists_slot (i : ℕ) (hi : i < 6) (s : ℕ) : ∃ ev : RQ →+* ZMod (prime i),
    ev (Ideal.Quotient.mk _ RingOk.X) = Digest.Transform.root (root i ^ 385) (s % 256) ∧
    (∀ κ : ZQ, ev (algebraMap ZQ RQ κ) = (κ.val : ℕ)) ∧ ∀ y, ev y = slotOf i s (limbOf i y) := by
  have : Fact (prime i).Prime := ⟨prime_prime i (by omega)⟩
  obtain ⟨r1, r2, r3⟩ := common_roots (i := i) (by omega)
  obtain ⟨ev, e1, e2⟩ := exists_ev (root_odd r1 (s % 256))
    (r2.pow_of_coprime (3 ^ (s / 2560)) (Nat.Coprime.pow_left _ (by norm_num)))
    (r3.pow_of_coprime (2 ^ (s / 256 % 10)) (Nat.Coprime.pow_left _ (by norm_num)))
  have hQ : ∀ a ∈ Ideal.span {(Q : RingOk)}, ev a = 0 := fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (prime_dvd_Q hi), zero_mul]
  refine ⟨Ideal.Quotient.lift _ ev hQ, e1, fun κ => ?_, fun y => ?_⟩
  · conv_lhs => rw [← ZMod.natCast_zmod_val κ]
    rw [map_natCast, map_natCast]
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.lift_mk, e2, slotOf_eq, wholeValue]
    exact valueAt_congr fun k _ => by rw [limbOf, coefficient_mk, down_val hi, map_intCast]

/-- A sum over a product of ranges. -/
theorem sum_range_mul {S : Type} [AddCommMonoid S] (m n : ℕ) (f : ℕ → S) :
    ∑ k ∈ range (m * n), f k = ∑ a ∈ range m, ∑ b ∈ range n, f (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm m n]
theorem valueAt_split {S : Type} [CommRing S] (x z u : S) (c : ℕ → S) : valueAt x z u c =
    ∑ a ∈ range 6, (∑ b ∈ range 10, (∑ i ∈ range 256, c (2560 * a + 256 * b + i) * x ^ i) * u ^ 2 ^ b) * z ^ 3 ^ a := by
  rw [valueAt, show 60 * 256 = 6 * 2560 from rfl, sum_range_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [show range 2560 = range (10 * 256) from rfl, sum_range_mul, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hb hi
  rw [show (2560 * a + (256 * b + i)) % 256 = i by omega, show (2560 * a + (256 * b + i)) / 2560 = a by omega,
    show (2560 * a + (256 * b + i)) / 256 % 10 = b by omega, ← add_assoc]
  ring
/-- The matrix of a normal basis is invertible. -/
theorem axis_inj {r g : ℕ} {w : ZMod p} (hw : IsPrimitiveRoot w r) (hr : 1 < r)
    (inj : ∀ a < r - 1, ∀ b < r - 1, g ^ a % r = g ^ b % r → a = b) (pos : ∀ a < r - 1, 0 < g ^ a % r)
    {d : ℕ → ZMod p} (h : ∀ a < r - 1, ∑ k ∈ range (r - 1), d k * (w ^ g ^ a) ^ g ^ k = 0) : ∀ k < r - 1, d k = 0 := by
  let P : Polynomial (ZMod p) := ∑ k ∈ range (r - 1), Polynomial.monomial (g ^ k % r) (d k)
  have hdeg : P.natDegree ≤ r - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_monomial_le _).trans (by have := Nat.mod_lt (g ^ k) (show 0 < r by omega); omega)
  have hne (a : ℕ) : w ^ g ^ a ≠ 0 := pow_ne_zero _ (hw.ne_zero (by omega))
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      (insert 0 ((range (r - 1)).image fun a => w ^ g ^ a)) (fun y hy => ?_) ?_
    · simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rcases mem_insert.1 hy with rfl | hy
      · exact sum_eq_zero fun k hk => by rw [zero_pow (pos k (mem_range.1 hk)).ne', mul_zero]
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
        rw [← h a (mem_range.1 ha)]
        refine sum_congr rfl fun k _ => ?_
        rw [← pow_mod_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow])]
    · rw [card_insert_of_notMem (fun h0 => by obtain ⟨a, _, e⟩ := mem_image.1 h0; exact hne a e),
        card_image_of_injOn, card_range]
      · omega
      · intro a ha b hb e
        refine inj a (by simpa using ha) b (by simpa using hb) (hw.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_)
        rw [← pow_mod_of_pow_eq_one hw.pow_eq_one, ← pow_mod_of_pow_eq_one hw.pow_eq_one]; exact e
  intro k hk
  have := congrArg (Polynomial.coeff · (g ^ k % r)) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rwa [sum_eq_single k (fun b hb hbk => if_neg fun e => hbk (inj b (mem_range.1 hb) k hk e))
    (fun hn => absurd (mem_range.2 hk) hn), if_pos rfl] at this
theorem two_unit (h11 : 11 < p) : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ fun h => by
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
  omega
/-- The values at the roots of X ^ 256 + 1 fix a row. -/
theorem rowValue_inj {ψ : ZMod p} (h11 : 11 < p) (hψ : ψ ^ 256 = -1) {f : ℕ → ZMod p} (h : ∀ i < 256, rowValue ψ f i = 0) :
    ∀ k < 256, f k = 0 :=
  Digest.Transform.zero_of_values hψ (two_unit h11) fun i hi => by
    rw [← h i hi, Digest.Transform.blockEval, Nat.div_eq_of_lt hi, rowValue]; simp
/-- The slots fix the coefficients. -/
theorem wholeValue_inj {ψ : ZMod p} (h11 : 11 < p) (hψ : ψ ^ 256 = -1) (hz : IsPrimitiveRoot z 7) (hu : IsPrimitiveRoot u 11)
    {c c' : ℕ → ZMod p} (h : ∀ s < 15360, wholeValue ψ z u c s = wholeValue ψ z u c' s) : ∀ k < 15360, c k = c' k := by
  have h0 (a' : ℕ) (ha : a' < 6) (b' : ℕ) (hb : b' < 10) (j : ℕ) (hj : j < 256) :
      valueAt (Digest.Transform.root ψ j) (z ^ 3 ^ a') (u ^ 2 ^ b') (fun k => c k - c' k) = 0 := by
    have := h (2560 * a' + 256 * b' + j) (by omega)
    rw [wholeValue, wholeValue, show (2560 * a' + 256 * b' + j) % 256 = j by omega,
      show (2560 * a' + 256 * b' + j) / 2560 = a' by omega, show (2560 * a' + 256 * b' + j) / 256 % 10 = b' by omega] at this
    simp only [valueAt, sub_mul, sum_sub_distrib] at this ⊢
    exact sub_eq_zero.2 this
  simp only [valueAt_split] at h0
  intro k hk
  have h1 (b' : ℕ) (hb : b' < 10) (j : ℕ) (hj : j < 256) :=
    axis_inj (g := 3) hz (by norm_num) (by decide) (by decide) (fun a' ha => h0 a' ha b' hb j hj) (k / 2560) (by omega)
  have h2 (j : ℕ) (hj : j < 256) :=
    axis_inj (g := 2) hu (by norm_num) (by decide) (by decide) (fun b' hb => h1 b' hb j hj) (k / 256 % 10) (by omega)
  have h3 := rowValue_inj h11 hψ (f := fun i => c (2560 * (k / 2560) + 256 * (k / 256 % 10) + i) -
    c' (2560 * (k / 2560) + 256 * (k / 256 % 10) + i)) h2 (k % 256) (by omega)
  rw [show 2560 * (k / 2560) + 256 * (k / 256 % 10) + k % 256 = k by omega] at h3
  exact sub_eq_zero.1 h3
/-- Residues modulo the six primes fix a value modulo Q. -/
theorem eq_of_residues {a b : ZQ} (h : ∀ i < 6, a.val % prime i = b.val % prime i) : a = b := by
  have hc : Pairwise (Function.onFun Nat.Coprime primes) := by
    intro i j hij; revert i j; decide +kernel
  have : a.val ≡ b.val [MOD Q] := by
    generalize a.val = a' at h ⊢
    generalize b.val = b' at h ⊢
    rw [Nat.modEq_iff_dvd, Q, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => Nat.isCoprime_iff_coprime.2 (hc hij)) fun i _ => ?_
    rw [← prime_primes]; exact Nat.modEq_iff_dvd.1 (h i i.isLt)
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 this
/-- The value of a product of rows. -/
theorem rowValue_ringMul {ψ : ZMod p} (hψ : ψ ^ 256 = -1) {n : ℕ} (a : Fin 256 → ZMod p) (v : Common.Vec n (ZMod p)) (j : Fin n)
    (i : ℕ) : rowValue ψ (fun k => Common.ringMul a v j (Fin.ofNat 256 k)) i =
      rowValue ψ (fun k => a (Fin.ofNat 256 k)) i * rowValue ψ (fun k => v (finProdFinEquiv (j, Fin.ofNat 256 k))) i := by
  have e (k : Fin 256) : Fin.ofNat 256 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [rowValue, Finset.sum_range, e]
  exact Fips204.eval_mul1 (Digest.Transform.root_pow hψ i) a fun k => v (finProdFinEquiv (j, k))

end Refine.GraupelFhe
