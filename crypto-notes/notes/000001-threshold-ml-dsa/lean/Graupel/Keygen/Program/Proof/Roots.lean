import Graupel.Keygen.Program.Statement.Program
import Moulin.Proof.Signer.Whole.AlgRingRoot
/-! # Products on the bases of roots of unity -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Polynomial (X C cyclotomic)

/-- The maps to points multiply. The values of two elements at the points, multiplied and mapped back, give the product modulo
the polynomial. The map to the fifth roots is inverted. -/
def Multiplies : Prop := fromParts * toParts = 1 ∧ ∀ u v : Fin 60 → Fp,
  let of (w : Fin 60 → Fp) : Polynomial Fp := ∑ j, C (w j) * X ^ exponent j
  cyclotomic 77 Fp ∣ of (fromPoints.mulVec (toPoints.mulVec u * toPoints.mulVec v)) - of u * of v
namespace Sizes
/-! ## Sums -/
theorem swap (s t : Finset ℕ) (W : ℕ → Fp) (D : ℕ → ℕ → Fp) (Y : ℕ → ℕ → ℕ → Fp) :
    ∑ n ∈ s, W n * ∑ j ∈ t, ∑ k ∈ t, D j k * Y j k n = ∑ j ∈ t, ∑ k ∈ t, D j k * ∑ n ∈ s, W n * Y j k n := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun n _ => by ring
theorem bilinear {m q : ℕ} {F : ℕ → Fp} {T : ℕ → ℕ → Fp} {D : ℕ → ℕ → ℤ}
    (h : ∀ j < m, ∀ k < m, ∑ r ∈ range q, F r * (T r j * T r k) = D j k) (α β : ℕ → Fp) :
    ∑ r ∈ range q, F r * ((∑ j ∈ range m, T r j * α j) * ∑ k ∈ range m, T r k * β k) =
      ∑ j ∈ range m, ∑ k ∈ range m, D j k * (α j * β k) := by
  have e (r : ℕ) : (∑ j ∈ range m, T r j * α j) * ∑ k ∈ range m, T r k * β k =
      ∑ j ∈ range m, ∑ k ∈ range m, (α j * β k) * (T r j * T r k) := by
    rw [sum_mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [swap]
  exact sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [h j (mem_range.1 hj) k (mem_range.1 hk), mul_comm]
theorem sum_runs {S : Type} [AddCommMonoid S] (f : ℕ → S) (c m : ℕ) :
    ∑ j ∈ range (c * m), f j = ∑ b ∈ range m, ∑ k ∈ range c, f (c * b + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The coordinate of y ^ s at y ^ g ^ a, for a primitive root y of order p. -/
def coord (p g a s : ℕ) : ℤ := if s % p = 0 then -1 else if g ^ a % p = s % p then 1 else 0
theorem pow_order {S : Type} [CommRing S] {y : S} {p : ℕ} (hy : ∑ s ∈ range p, y ^ s = 0) : y ^ p = 1 := by
  have := geom_sum_mul y p
  rw [hy, zero_mul] at this
  exact (sub_eq_zero.1 this.symm)
theorem power_eq {S : Type} [CommRing S] {y : S} {p g : ℕ} (hp : 0 < p) (hy : ∑ s ∈ range p, y ^ s = 0)
    (onto : (range (p - 1)).image (g ^ · % p) = Ico 1 p)
    (inj : ∀ a ∈ range (p - 1), ∀ b ∈ range (p - 1), g ^ a % p = g ^ b % p → a = b) (s : ℕ) :
    y ^ s = ∑ a ∈ range (p - 1), (coord p g a s : S) * y ^ g ^ a := by
  have one := pow_order hy
  have e : ∑ a ∈ range (p - 1), (coord p g a s : S) * y ^ g ^ a =
      ∑ e ∈ Ico 1 p, (if s % p = 0 then -1 else if e = s % p then 1 else 0) * y ^ e := by
    rw [← onto, sum_image inj]
    refine sum_congr rfl fun a _ => ?_
    rw [← pow_eq_pow_mod _ one, coord]
    split_ifs <;> simp
  rw [e, pow_eq_pow_mod s one]
  by_cases h : s % p = 0
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp] at hy
    simp only [h, if_true, neg_one_mul, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hy
  · simp only [h, if_false, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', if_pos (mem_Ico.2 ⟨by omega, Nat.mod_lt _ hp⟩)]

theorem entry_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) Fp) (B : Matrix (Fin n) (Fin k) Fp) {i j : ℕ} (hi : i < m) (hj : j < k) :
    ∑ r ∈ range n, entry A i r * entry B r j = (A * B) ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range fun r => entry A i r * entry B r j]
  exact sum_congr rfl fun r _ => by simp [entry, hi, hj]

/-! ## The fifth roots -/
theorem fifth : rootOf 5 ^ 5 = 1 := by
  rw [rootOf, ← pow_mul, show (Moulin.P - 1) / 5 * 5 = Moulin.P - 1 by decide +kernel]
  exact ZMod.pow_card_sub_one_eq_one (by decide +kernel)
theorem parts (h : fromParts * toParts = 1) {c a b : ℕ} (hc : c < 4) (ha : a < 4) (hb : b < 4) :
    ∑ r ∈ range 4, entry fromParts c r * (entry toParts r a * entry toParts r b) = coord 5 2 c (2 ^ a + 2 ^ b) := by
  have at' {r a : ℕ} (hr : r < 4) (ha : a < 4) : entry toParts r a = (rootOf 5 ^ 2 ^ r) ^ 2 ^ a := by
    rw [entry, dif_pos ⟨hr, ha⟩, toParts, ← pow_eq_pow_mod _ fifth, ← pow_mul, ← pow_add]
  have ne : rootOf 5 ≠ 1 := fun e => by
    have h0 := entry_mul fromParts toParts (i := 0) (j := 0) (by norm_num) (by norm_num)
    have h1 := entry_mul fromParts toParts (i := 0) (j := 1) (by norm_num) (by norm_num)
    rw [sum_congr rfl fun r hr => by rw [at' (mem_range.1 hr) (by norm_num), e, one_pow, one_pow], h] at h0 h1
    rw [h0] at h1
    simp [Matrix.one_apply] at h1
  have order : orderOf (rootOf 5) = 5 := by
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact orderOf_eq_prime fifth ne
  have sum (r : ℕ) : ∑ s ∈ range 5, (rootOf 5 ^ 2 ^ r) ^ s = 0 := by
    have ne : rootOf 5 ^ 2 ^ r ≠ 1 := fun e => by
      have := orderOf_dvd_of_pow_eq_one e
      rw [order] at this
      exact absurd ((Nat.prime_five.dvd_of_dvd_pow this)) (by norm_num)
    rw [geom_sum_eq ne, ← pow_mul, mul_comm, pow_mul, fifth, one_pow, sub_self, zero_div]
  have e (r : ℕ) (hr : r ∈ range 4) : entry fromParts c r * (entry toParts r a * entry toParts r b) =
      ∑ d ∈ range 4, (coord 5 2 d (2 ^ a + 2 ^ b) : Fp) * (entry fromParts c r * entry toParts r d) := by
    have hr := mem_range.1 hr
    rw [at' hr ha, at' hr hb, ← pow_add, power_eq (g := 2) (by norm_num) (sum r) (by decide) (by decide), mul_sum]
    exact sum_congr rfl fun d hd => by rw [at' hr (mem_range.1 hd)]; ring
  rw [sum_congr rfl e, sum_comm, sum_eq_single c (fun d hd ne => ?_) fun n => absurd (mem_range.2 hc) n]
  · rw [← mul_sum, entry_mul _ _ hc hc, h, Matrix.one_apply_eq, mul_one]
  · rw [← mul_sum, entry_mul _ _ hc (mem_range.1 hd), h, Matrix.one_apply_ne fun e => ne (Fin.mk.inj e).symm, mul_zero]
theorem parts_count : ∀ c < 4, ∑ a ∈ range 4, ∑ b ∈ range 4, (coord 5 2 c (2 ^ a + 2 ^ b)).natAbs ≤ 7 := by decide +kernel

/-! ## The units modulo the 77th cyclotomic polynomial -/
def units (i j k : ℕ) : ℤ := coord 7 3 (i / 10) (3 ^ (j / 10) + 3 ^ (k / 10)) * coord 11 2 (i % 10) (2 ^ (j % 10) + 2 ^ (k % 10))
theorem units_count (i : ℕ) (hi : i < 60) : ∑ j ∈ range 60, ∑ k ∈ range 60, (units i j k).natAbs ≤ 209 := by
  have h7 : ∀ b < 6, ∑ a ∈ range 6, ∑ a' ∈ range 6, (coord 7 3 b (3 ^ a + 3 ^ a')).natAbs ≤ 11 := by decide +kernel
  have h11 : ∀ c < 10, ∑ e ∈ range 10, ∑ e' ∈ range 10, (coord 11 2 c (2 ^ e + 2 ^ e')).natAbs ≤ 19 := by decide +kernel
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul (h7 (i / 10) (by omega)) (h11 (i % 10) (by omega)))
  rw [show 60 = 10 * 6 from rfl, sum_runs, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun e he => ?_
  rw [sum_runs, sum_mul_sum]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun e' he' => ?_
  have := mem_range.1 he; have := mem_range.1 he'
  rw [units, Int.natAbs_mul, show (10 * a + e) / 10 = a by omega, show (10 * a + e) % 10 = e by omega,
    show (10 * a' + e') / 10 = a' by omega, show (10 * a' + e') % 10 = e' by omega]
abbrev Z : AdjoinRoot (cyclotomic 77 Fp) := AdjoinRoot.root _
theorem root_sum {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (apart : ¬ p ∣ n) (e : n * p = 77) : ∑ s ∈ range n, (Z ^ p) ^ s = 0 := by
  haveI : Fact n.Prime := ⟨hn⟩
  have h := congrArg (AdjoinRoot.mk (cyclotomic 77 Fp)) (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp apart Fp)
  rw [e, map_mul, AdjoinRoot.mk_self, zero_mul, Polynomial.cyclotomic_prime Fp n, map_sum, map_sum] at h
  simpa only [map_pow, Polynomial.expand_X, AdjoinRoot.mk_X] using h
theorem seven : ∑ s ∈ range 7, (Z ^ 11) ^ s = 0 := root_sum (by norm_num) (by norm_num) (by norm_num) rfl
theorem eleven : ∑ s ∈ range 11, (Z ^ 7) ^ s = 0 := root_sum (by norm_num) (by norm_num) (by norm_num) rfl
theorem full : Z ^ 77 = 1 := (pow_mul Z 11 7).trans (pow_order seven)
theorem unit_eq (j : ℕ) : Z ^ exponent j = (Z ^ 11) ^ 3 ^ (j / 10) * (Z ^ 7) ^ 2 ^ (j % 10) := by
  rw [exponent, ← pow_eq_pow_mod _ full, pow_add, pow_mul, pow_mul]
theorem unit_mul (j k : ℕ) : Z ^ exponent j * Z ^ exponent k = ∑ i ∈ range 60, (units i j k : AdjoinRoot _) * Z ^ exponent i := by
  rw [unit_eq, unit_eq, mul_mul_mul_comm, ← pow_add, ← pow_add, power_eq (g := 3) (by norm_num) seven (by decide) (by decide),
    power_eq (g := 2) (by norm_num) eleven (by decide) (by decide), sum_mul_sum, show 60 = 10 * 6 from rfl, sum_runs]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [unit_eq, units, show (10 * b + c) / 10 = b by omega, show (10 * b + c) % 10 = c by omega]
  push_cast
  ring
attribute [local irreducible] fromPoints toPoints exponent
/-- The element with the components w. -/
def elementOf (w : Fin 60 → Fp) : Polynomial Fp := ∑ j, C (w j) * X ^ exponent j
theorem element_single (j : Fin 60) : elementOf (Pi.single j 1) = X ^ exponent j := by
  rw [elementOf, sum_eq_single j (fun k _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
  simp
theorem element_sub (v w : Fin 60 → Fp) : elementOf (v - w) = elementOf v - elementOf w := by
  simp only [elementOf, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
theorem det_ne (h : Multiplies) : (reduced (n := 60) exponent).det ≠ 0 := fun e => by
  have zero : fromPoints = 0 := by
    rw [fromPoints, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [e]; exact not_isUnit_zero), Matrix.zero_mul, Matrix.zero_mul]
  have d : cyclotomic 77 Fp ∣ elementOf _ - elementOf _ * elementOf _ := h.2 (Pi.single 0 1) (Pi.single 0 1)
  rw [zero, Matrix.zero_mulVec, element_single, ← AdjoinRoot.mk_eq_zero] at d
  have z : elementOf 0 = 0 := by simp [elementOf]
  rw [z, zero_sub, ← pow_add, map_neg, neg_eq_zero, map_pow, AdjoinRoot.mk_X] at d
  have u : IsUnit Z := IsUnit.of_pow_eq_one full (by norm_num)
  have deg : (cyclotomic 77 Fp).degree ≠ 0 := (Polynomial.degree_cyclotomic_pos 77 Fp (by norm_num)).ne'
  haveI := AdjoinRoot.nontrivial _ deg
  exact (u.pow _).ne_zero d
theorem unique (h : Multiplies) {w : Fin 60 → Fp} (d : cyclotomic 77 Fp ∣ elementOf w) : w = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero (det_ne h) (funext fun r => ?_)
  have z := (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.cyclotomic.monic 77 Fp)).2 d
  have lin : Polynomial.modByMonic (elementOf w) (cyclotomic 77 Fp) =
      ∑ j, w j • Polynomial.modByMonic (X ^ exponent j) (cyclotomic 77 Fp) := by
    have := map_sum (Polynomial.modByMonicHom (cyclotomic 77 Fp)) (fun j : Fin 60 => w j • (X ^ exponent j : Polynomial Fp)) univ
    simpa only [Polynomial.modByMonicHom_apply, map_smul, elementOf, ← Polynomial.smul_eq_C_mul] using this
  have := congrArg (Polynomial.coeff · r) (lin.symm.trans z)
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero] at this
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  exact (sum_congr rfl fun j _ => by rw [reduced, mul_comm]).trans this
theorem points (h : Multiplies) {i j k : ℕ} (hi : i < 60) (hj : j < 60) (hk : k < 60) :
    ∑ r ∈ range 119, entry fromPoints i r * (entry toPoints r j * entry toPoints r k) = units i j k := by
  have d : cyclotomic 77 Fp ∣ elementOf _ - elementOf _ * elementOf _ := h.2 (Pi.single ⟨j, hj⟩ 1) (Pi.single ⟨k, hk⟩ 1)
  have d' : cyclotomic 77 Fp ∣ elementOf (fun i => units i j k) - X ^ exponent j * X ^ exponent k := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero, map_mul, map_pow, map_pow, AdjoinRoot.mk_X, unit_mul, elementOf, map_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (units i j k : AdjoinRoot (cyclotomic 77 Fp)) * Z ^ exponent i) 60]
    exact sum_congr rfl fun i _ => by simp
  rw [element_single, element_single] at d
  have d'' := dvd_sub d d'
  rw [sub_sub_sub_cancel_right, ← element_sub] at d''
  have e := congrFun (sub_eq_zero.1 (unique h d'')) ⟨i, hi⟩
  rw [Matrix.mulVec, dotProduct] at e
  rw [← Fin.sum_univ_eq_sum_range (fun r => entry fromPoints i r * (entry toPoints r j * entry toPoints r k)) 119]
  refine (sum_congr rfl fun r _ => ?_).trans e
  rw [Pi.mul_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one, entry, dif_pos ⟨hi, r.2⟩, entry, dif_pos ⟨r.2, hj⟩, entry,
    dif_pos ⟨r.2, hk⟩]
  rfl
end Sizes
end Graupel.Keygen.Program
