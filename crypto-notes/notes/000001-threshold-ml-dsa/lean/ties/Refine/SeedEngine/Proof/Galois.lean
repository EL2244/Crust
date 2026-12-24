import Refine.SeedEngine.Statement.Galois
import Refine.SeedEngine.Proof.Fields
import Mathlib.Dynamics.Newton
/-! # The Galois ring and the check ring map onto E and K, with the even elements as kernel -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Rust Finset Polynomial _root_.SeedEngine Rings

section General
variable {R S : Type} [CommRing R] [CommRing S]

theorem along_map (φ : R →+* S) (z : R) (d : ℕ) (f : ℕ → ℕ) : φ (along z d f) = along (φ z) d f := by simp [along, map_sum]
theorem along_congr (z : R) {d : ℕ} {f g : ℕ → ℕ} (h : ∀ i < d, (f i : R) = g i) : along z d f = along z d g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem cast_mod_pow {n : ℕ} (h : (2 : R) ^ n = 0) (a : ℕ) : ((a % 2 ^ n : ℕ) : R) = a := by
  conv_rhs => rw [← Nat.mod_add_div a (2 ^ n)]
  push_cast; rw [h]; ring
theorem cast_of_modEq {n : ℕ} (h : (2 : R) ^ n = 0) {a b : ℕ} (e : a % 2 ^ n = b % 2 ^ n) : (a : R) = b := by
  rw [← cast_mod_pow h a, e, cast_mod_pow h]
theorem along_mod {n : ℕ} (h : (2 : R) ^ n = 0) (z : R) (d : ℕ) (f : ℕ → ℕ) : along z d (fun i => f i % 2 ^ n) = along z d f :=
  along_congr z fun _ _ => cast_mod_pow h _
theorem pow_zero_of_le {n w : ℕ} (h : (2 : R) ^ n = 0) (le : n ≤ w) : (2 : R) ^ w = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, h, zero_mul]
theorem digits_along (z : R) {a d : ℕ} (h : a < 2 ^ d) : digits z a = along z d fun i => (a.testBit i).toNat := digits_eq z h
theorem modulusE_map (φ : R →+* S) (m : ℕ) (z : R) : φ (modulusE m z) = modulusE m (φ z) := by simp [modulusE, digits_map]
theorem modulusK_map (φ : R →+* S) (z : R) : φ (modulusK z) = modulusK (φ z) := by simp [modulusK]
theorem two_dvd_along (z : R) {d : ℕ} {f : ℕ → ℕ} (h : ∀ i < d, 2 ∣ f i) : 2 ∣ along z d f :=
  dvd_sum fun i hi => Dvd.dvd.mul_right (by exact_mod_cast Nat.cast_dvd_cast (α := R) (h i (mem_range.1 hi))) _
theorem along_two [CharP R 2] (z : R) (d : ℕ) (f : ℕ → ℕ) :
    along z d f = digits z (Nat.ofBits fun c : Fin d => (f c).testBit 0) := by
  rw [digits_along z (Nat.ofBits_lt_two_pow _)]
  refine along_congr z fun i hi => ?_
  rw [Nat.testBit_ofBits_lt _ _ hi, ← cast_mod_pow (n := 1) (by simpa using CharP.cast_eq_zero R 2) (f i)]
  simp only [Nat.testBit_zero, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (f i) with e | e <;> simp [e]
theorem aeval_map [i : Algebra ℤ R] [j : Algebra ℤ S] (φ : R →+* S) (z : R) (p : ℤ[X]) : φ (aeval z p) = aeval (φ z) p := by
  obtain rfl := Subsingleton.elim i (Ring.toIntAlgebra R)
  obtain rfl := Subsingleton.elim j (Ring.toIntAlgebra S)
  exact (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm
theorem along_aeval [Algebra ℤ R] (z : R) (d : ℕ) (f : ℕ → ℕ) : along z d f = aeval z (along (X : ℤ[X]) d f) := by
  have := along_map (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom X d f
  simpa using this.symm

/-- One step of Newton's rule for an inverse doubles the power of 2 that divides the error. -/
theorem newton_step {a h : R} {k : ℕ} (e : (2 : R) ^ k ∣ a * h - 1) : (2 : R) ^ (2 * k) ∣ a * (h * (2 - a * h)) - 1 := by
  obtain ⟨t, ht⟩ := e
  exact ⟨-t ^ 2, by rw [two_mul, pow_add]; linear_combination (-(a * h - 1) - 2 ^ k * t) * ht⟩
theorem inverse_eq {a h : R} (e : a * h = 1) : Ring.inverse a = h := by
  rw [← Ring.inverse_mul_cancel_left a h (IsUnit.of_mul_eq_one _ e), e, mul_one]
theorem unit_of_odd {n : ℕ} (h : (2 : R) ^ n = 0) {a b : R} (e : 2 ∣ a * b - 1) : IsUnit a := by
  obtain ⟨t, ht⟩ := e
  have : IsNilpotent (2 * t) := ⟨n, by rw [mul_pow, h, zero_mul]⟩
  have u := this.isUnit_add_one
  rw [← ht, sub_add_cancel] at u
  exact isUnit_of_mul_isUnit_left u
end General

section Adjoin
variable {n d : ℕ} {f : (Zn n)[X]} (hf : f.Monic) (hd : f.natDegree = d)

theorem two_pow_adjoin (f : (Zn n)[X]) : (2 : AdjoinRoot f) ^ n = 0 := by
  have : ((2 ^ n : ℕ) : Zn n) = 0 := ZMod.natCast_self _
  have e := congrArg (AdjoinRoot.of f) this
  rw [map_natCast, map_zero] at e
  exact_mod_cast e

include hf hd
theorem along_inj {a b : ℕ → ℕ} (e : along (AdjoinRoot.root f) d a = along (AdjoinRoot.root f) d b) :
    ∀ i < d, a i % 2 ^ n = b i % 2 ^ n := by
  intro i hi
  have := coeffs_zero hf hd (fun i => (a i : Zn n) - b i) (by
    rw [← sub_eq_zero, along, along, ← sum_sub_distrib] at e
    rw [← e]
    exact sum_congr rfl fun i _ => by rw [map_sub, map_natCast, map_natCast, sub_mul]) i hi
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 this)
theorem along_onto (y : AdjoinRoot f) : ∃ l : List ℕ, l.length = d ∧ (∀ x ∈ l, x < 2 ^ n) ∧ along (AdjoinRoot.root f) d (l[·]!) = y := by
  let b := AdjoinRoot.powerBasis' hf
  obtain rfl : b.dim = d := hd
  refine ⟨List.ofFn fun i : Fin b.dim => (b.basis.repr y i).val, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ZMod.val_lt _
  · conv_rhs => rw [← b.basis.sum_repr y]
    rw [along, Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [getElem!_pos _ _ (by simp), List.getElem_ofFn, PowerBasis.basis_eq_pow, Algebra.smul_def]
    congr 1
    rw [← map_natCast (algebraMap (Zn n) (AdjoinRoot f)), ZMod.natCast_zmod_val]
theorem coordsOn_spec (y : AdjoinRoot f) : let l := coordsOn (AdjoinRoot.root f) d n y
    l.length = d ∧ (∀ x ∈ l, x < 2 ^ n) ∧ along (AdjoinRoot.root f) d (l[·]!) = y :=
  Classical.epsilon_spec (along_onto hf hd y)
theorem list_inj {a b : List ℕ} (la : a.length = d) (lb : b.length = d) (ha : ∀ x ∈ a, x < 2 ^ n) (hb : ∀ x ∈ b, x < 2 ^ n)
    (e : along (AdjoinRoot.root f) d (a[·]!) = along (AdjoinRoot.root f) d (b[·]!)) : a = b := by
  refine List.ext_getElem (la.trans lb.symm) fun i h1 h2 => ?_
  have := along_inj hf hd e i (la ▸ h1)
  simp only [getElem!_pos a i h1, getElem!_pos b i h2] at this
  rwa [Nat.mod_eq_of_lt (ha _ (List.getElem_mem h1)), Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))] at this
theorem coordsOn_along {l : List ℕ} (hl : l.length = d) (h : ∀ x ∈ l, x < 2 ^ n) :
    coordsOn (AdjoinRoot.root f) d n (along (AdjoinRoot.root f) d (l[·]!)) = l :=
  let s := coordsOn_spec hf hd (along (AdjoinRoot.root f) d (l[·]!))
  list_inj hf hd s.1 hl s.2.1 h s.2.2
/-- Coordinate i of a sum along the powers. -/
theorem coordsOn_get (a : ℕ → ℕ) {i : ℕ} (hi : i < d) :
    (coordsOn (AdjoinRoot.root f) d n (along (AdjoinRoot.root f) d a))[i]! = a i % 2 ^ n := by
  have s := coordsOn_spec hf hd (along (AdjoinRoot.root f) d a)
  have := along_inj hf hd s.2.2 i hi
  rw [← this, Nat.mod_eq_of_lt]
  rw [getElem!_pos (coordsOn _ d n _) i (hi.trans_eq s.1.symm)]
  exact s.2.1 _ (List.getElem_mem _)
end Adjoin

theorem monic_L (n : ℕ) : (modulusK X : (Zn n)[X]).Monic := by unfold modulusK; monicity!
theorem nontrivial_Zn {n : ℕ} (h : 1 ≤ n) : Nontrivial (Zn n) :=
  have : Fact (1 < 2 ^ n) := ⟨Nat.one_lt_two_pow (by omega)⟩
  inferInstance
theorem degree_L {n : ℕ} (h : 1 ≤ n) : (modulusK X : (Zn n)[X]).natDegree = 256 := by
  have := nontrivial_Zn h
  unfold modulusK; compute_degree!
theorem modulusE_eq {R : Type} [CommRing R] {m : ℕ} (h : Degree m) (z : R) :
    modulusE m z = if m = 8 then z ^ 8 + z ^ 4 + z ^ 3 + z + 1 else z ^ m + z + 1 := by
  have three : digits z 3 = z + 1 := by rw [digits_eq z (w := 2) (by norm_num)]; simp [sum_range_succ, Nat.testBit, add_comm]
  have big : digits z 27 = z ^ 4 + z ^ 3 + z + 1 := by
    rw [show 27 = 3 + 2 ^ 3 * 3 by norm_num, digits_add z (by norm_num), three]; ring
  rcases h with rfl | rfl | rfl <;> simp [modulusE, lowTerms, three, big, add_assoc]
theorem monic_G {m : ℕ} (h : Degree m) (n : ℕ) : (modulusE m X : (Zn n)[X]).Monic := by
  rw [modulusE_eq h]
  rcases h with rfl | rfl | rfl <;> simp only [reduceIte, Nat.reduceEqDiff] <;> monicity!
theorem degree_G {m n : ℕ} (hm : Degree m) (h : 1 ≤ n) : (modulusE m X : (Zn n)[X]).natDegree = m := by
  have := nontrivial_Zn h
  rw [modulusE_eq hm]
  rcases hm with rfl | rfl | rfl <;> simp only [reduceIte, Nat.reduceEqDiff] <;> compute_degree!

theorem two_pow_G (m : ℕ) {n w : ℕ} (h : n ≤ w) : (2 : GR m n) ^ w = 0 := pow_zero_of_le (two_pow_adjoin _) h
theorem two_pow_L {n w : ℕ} (h : n ≤ w) : (2 : Lam n) ^ w = 0 := pow_zero_of_le (two_pow_adjoin _) h
theorem root_G (m n : ℕ) : modulusE m (genG m n) = 0 := by
  rw [genG, ← AdjoinRoot.mk_X, ← modulusE_map, AdjoinRoot.mk_self]
theorem root_L (n : ℕ) : modulusK (genL n) = 0 := by
  rw [genL, ← AdjoinRoot.mk_X, ← modulusK_map, AdjoinRoot.mk_self]
theorem root_K : modulusK gen = 0 := by
  have root := AdjoinRoot.eval₂_root (X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at root
  exact root
theorem root_E {m : ℕ} (h : Degree m) : modulusE m (zeta m) = 0 := by
  rw [modulusE, zeta_root h, inE, CharTwo.add_self_eq_zero]

/-- Reduction modulo 2, from the check ring onto K and from the Galois ring onto the image of E. -/
def redL {n : ℕ} (h : 1 ≤ n) : Lam n →+* K :=
  AdjoinRoot.lift (ZMod.castHom (dvd_pow_self 2 (by omega)) K) gen (by
    rw [← coe_eval₂RingHom, modulusK_map, coe_eval₂RingHom, eval₂_X, root_K])
def redG {m n : ℕ} (hm : Degree m) (h : 1 ≤ n) : GR m n →+* K :=
  AdjoinRoot.lift (ZMod.castHom (dvd_pow_self 2 (by omega)) K) (zeta m) (by
    rw [← coe_eval₂RingHom, modulusE_map, coe_eval₂RingHom, eval₂_X, root_E hm])
variable {m n : ℕ} (hm : Degree m) (h : 1 ≤ n)
@[simp] theorem redL_gen : redL h (genL n) = gen := AdjoinRoot.lift_root _
@[simp] theorem redG_gen : redG hm h (genG m n) = zeta m := AdjoinRoot.lift_root _
theorem redG_inG (a : ℕ) : redG hm h (inG m n a) = inE m a := by rw [inG, digits_map, redG_gen, inE]
theorem redL_digits (a : ℕ) : redL h (digits (genL n) a) = digits gen a := by rw [digits_map, redL_gen]
theorem redL_along (f : ℕ → ℕ) : redL h (along (genL n) 256 f) = digits gen (Nat.ofBits fun c : Fin 256 => (f c).testBit 0) := by
  rw [along_map, redL_gen, along_two]
theorem redG_along (f : ℕ → ℕ) : redG hm h (along (genG m n) m f) = inE m (Nat.ofBits fun c : Fin m => (f c).testBit 0) := by
  rw [along_map, redG_gen, along_two, inE]
theorem even_of_bits {d : ℕ} {f : ℕ → ℕ} (e : (Nat.ofBits fun c : Fin d => (f c).testBit 0) = 0) : ∀ i < d, 2 ∣ f i := by
  intro i hi
  have := congrArg (·.testBit i) e
  simp only [Nat.testBit_ofBits_lt _ _ hi, Nat.zero_testBit, Nat.testBit_zero, decide_eq_false_iff_not] at this
  omega
theorem ker_L {y : Lam n} (e : redL h y = 0) : 2 ∣ y := by
  obtain ⟨l, -, -, rfl⟩ := along_onto (monic_L n) (degree_L h) y
  refine two_dvd_along _ (even_of_bits (digits_gen_inj (Nat.ofBits_lt_two_pow _) (Nat.two_pow_pos _) ?_))
  rw [digits_zero, ← e]; exact (redL_along h _).symm
theorem ker_G {y : GR m n} (e : redG hm h y = 0) : 2 ∣ y := by
  obtain ⟨l, -, -, rfl⟩ := along_onto (monic_G hm n) (degree_G hm h) y
  refine two_dvd_along _ (even_of_bits (inE_inj hm (Nat.ofBits_lt_two_pow _) (Nat.two_pow_pos _) ?_))
  rw [show inE m 0 = 0 from digits_zero _, ← e]; exact (redG_along hm h _).symm
theorem red_two {A : Type} [CommRing A] (φ : A →+* K) {y : A} (e : 2 ∣ y) : φ y = 0 := by
  obtain ⟨t, rfl⟩ := e
  rw [map_mul, map_ofNat, show (2 : K) = 0 from CharTwo.two_eq_zero, zero_mul]
theorem redL_onto (x : K) : ∃ y, redL h y = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨p, rfl⟩ := map_surjective (Int.castRingHom (ZMod 2)) (ZMod.ringHom_surjective _) p
  refine ⟨aeval (genL n) p, ?_⟩
  rw [aeval_map, redL_gen, ← AdjoinRoot.aeval_eq, ← algebraMap_int_eq, aeval_map_algebraMap]; rfl
theorem over_iff (y : Lam n) (x : K) : Over y x ↔ redL h y = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl, rfl⟩; rw [aeval_map, redL_gen]
  · rintro rfl
    obtain ⟨l, -, -, rfl⟩ := along_onto (monic_L n) (degree_L h) y
    exact ⟨_, (along_aeval _ _ _).symm, by rw [← along_aeval, along_map]; exact congrArg (along · _ _) (redL_gen h).symm⟩
theorem overE_iff (y : GR m n) (x : K) : OverE y x ↔ redG hm h y = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl, rfl⟩; rw [aeval_map, redG_gen]
  · rintro rfl
    obtain ⟨l, -, -, rfl⟩ := along_onto (monic_G hm n) (degree_G hm h) y
    exact ⟨_, (along_aeval _ _ _).symm, by rw [← along_aeval, along_map]; exact congrArg (along · _ _) (redG_gen hm h).symm⟩
theorem unit_L (y : Lam n) : IsUnit y ↔ redL h y ≠ 0 := by
  refine ⟨fun u => (u.map _).ne_zero, fun ne => ?_⟩
  obtain ⟨c, hc⟩ := (isUnit_K ne).exists_right_inv
  obtain ⟨b, rfl⟩ := redL_onto h c
  exact unit_of_odd (two_pow_L le_rfl) (b := b) (ker_L h (by rw [map_sub, map_mul, hc, map_one, sub_self]))
theorem unit_G (y : GR m n) : IsUnit y ↔ redG hm h y ≠ 0 := by
  refine ⟨fun u => (u.map _).ne_zero, fun ne => ?_⟩
  obtain ⟨l, -, -, rfl⟩ := along_onto (monic_G hm n) (degree_G hm h) y
  have e := redG_along hm h (l[·]!)
  have lt := Nat.ofBits_lt_two_pow fun c : Fin m => (l[c.val]!).testBit 0
  have z : (Nat.ofBits fun c : Fin m => (l[c.val]!).testBit 0) ≠ 0 := fun z => ne (e.trans (by rw [z]; exact digits_zero _))
  refine unit_of_odd (two_pow_G m le_rfl) (b := inG m n (powE m (Nat.ofBits fun c : Fin m => (l[c.val]!).testBit 0) (2 ^ m - 2))) (ker_G hm h ?_)
  rw [map_sub, map_mul, redG_inG, map_one, sub_eq_zero]
  exact (congrArg (· * _) e).trans (inE_mul_inv hm lt z)
include hm in
theorem unit_inG {a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (ne : a ≠ b) : IsUnit (inG m n a - inG m n b) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have : (1 : GR m 0) = 0 := by simpa using two_pow_G m (n := 0) (w := 0) le_rfl
    have := subsingleton_of_zero_eq_one this.symm
    exact isUnit_of_subsingleton _
  rw [unit_G hm h, map_sub, redG_inG, redG_inG, sub_ne_zero]
  exact fun e => ne (inE_inj hm ha hb e)
include h in
theorem nodes_L : Nodes (nodeL n) := fun a ha b hb ne => by
  rw [unit_L h, map_sub, nodeL, nodeL, redL_digits, redL_digits]
  exact (nodes_K a ha b hb ne).ne_zero
theorem meets_L (y : Lam n) : Meets (nodeL n) y ↔ Meets nodeK (redL h y) := by
  refine exists_congr fun a => and_congr_right fun _ => not_congr ?_
  rw [unit_L h, map_sub, nodeL, redL_digits]
  exact ⟨isUnit_K, IsUnit.ne_zero⟩
theorem nilpotent_L (y : Lam n) : IsNilpotent y ↔ redL h y = 0 := by
  refine ⟨fun e => by_contra fun ne => (isUnit_K ne).not_isNilpotent (e.map _), fun e => ?_⟩
  obtain ⟨t, rfl⟩ := ker_L h e
  exact ⟨n, by rw [mul_pow, two_pow_L le_rfl, zero_mul]⟩

/-- The derivative of the modulus of E. -/
def slopeE {R : Type} [CommRing R] (m : ℕ) (z : R) : R := aeval z (derivative (modulusE m (X : ℤ[X])))
theorem slopeE_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) (z : R) : φ (slopeE m z) = slopeE m (φ z) :=
  aeval_map φ z _
theorem aeval_modulusE {R : Type} [CommRing R] [Algebra ℤ R] (m : ℕ) (z : R) : aeval z (modulusE m (X : ℤ[X])) = modulusE m z := by
  have := modulusE_map (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom m X
  simpa using this
include hm in
theorem slopeE_eq {R : Type} [CommRing R] (z : R) :
    slopeE m z = if m = 8 then 8 * z ^ 7 + 4 * z ^ 3 + 3 * z ^ 2 + 1 else m * z ^ (m - 1) + 1 := by
  rw [slopeE, modulusE_eq hm]
  rcases hm with rfl | rfl | rfl <;> simp [map_ofNat]
include hm in
theorem slope_zeta : slopeE m (zeta m) ≠ 0 := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [slopeE_eq hm]
  rcases hm with rfl | rfl | rfl
  · simp [two]
  · rw [if_neg (by norm_num), show ((4 : ℕ) : K) = 2 * 2 by norm_num, two]; simp
  · rw [if_pos rfl]
    have e (z : K) : 8 * z ^ 7 + 4 * z ^ 3 + 3 * z ^ 2 + 1 = digits z (1 + 2 ^ 2 * 1) := by
      rw [digits_add _ (by norm_num), digits_one]
      linear_combination (4 * z ^ 7 + 2 * z ^ 3 + z ^ 2) * two
    rw [e]
    exact (isUnit_inE (.inr (.inr rfl)) (by norm_num) (by norm_num)).ne_zero
include hm h in
theorem exists_zetaL : ∃! y : Lam n, modulusE m y = 0 ∧ Over y (zeta m) := by
  obtain ⟨x, hx⟩ := redL_onto h (zeta m)
  have := @existsUnique_nilpotent_sub_and_aeval_eq_zero ℤ (Lam n) _ _ (Ring.toIntAlgebra _) (modulusE m X) x
    (by rw [nilpotent_L h, aeval_modulusE, modulusE_map, hx, root_E hm])
    (by have := slopeE_map (redL h) m x; rw [hx] at this; exact (unit_L h _).2 (this ▸ slope_zeta hm))
  refine (existsUnique_congr fun y => ?_).1 this
  rw [nilpotent_L h, map_sub, hx, sub_eq_zero, aeval_modulusE, over_iff h, and_comm, eq_comm (a := zeta m)]
include hm in
theorem zetaL_spec : modulusE m (zetaL m n) = 0 ∧ redL h (zetaL m n) = zeta m := by
  have := Classical.epsilon_spec (exists_zetaL hm h).exists
  exact ⟨this.1, (over_iff h _ _).1 this.2⟩
include hm in
theorem eq_zetaL {y : Lam n} (root : modulusE m y = 0) (e : redL h y = zeta m) : y = zetaL m n :=
  (exists_zetaL hm h).unique ⟨root, (over_iff h _ _).2 e⟩ ⟨(zetaL_spec hm h).1, (over_iff h _ _).2 (zetaL_spec hm h).2⟩
/-- The image of the Galois ring in the check ring. -/
def embedL : GR m n →+* Lam n := AdjoinRoot.lift (AdjoinRoot.of _) (zetaL m n) (by
  rw [← coe_eval₂RingHom, modulusE_map, coe_eval₂RingHom, eval₂_X, (zetaL_spec hm h).1])
@[simp] theorem embedL_gen : embedL hm h (genG m n) = zetaL m n := AdjoinRoot.lift_root _
theorem embedL_along (f : ℕ → ℕ) : embedL hm h (along (genG m n) m f) = along (zetaL m n) m f := by rw [along_map, embedL_gen]
theorem embedL_eq (y : GR m n) : embedL hm h y = intoL m n y := by
  conv_lhs => rw [← (coordsOn_spec (monic_G hm n) (degree_G hm h) y).2.2]
  exact embedL_along hm h _
include hm h in
theorem intoL_along (f : ℕ → ℕ) : intoL m n (along (genG m n) m f) = along (zetaL m n) m f := by
  rw [← embedL_eq hm h, embedL_along]
theorem red_embedL (y : GR m n) : redL h (embedL hm h y) = redG hm h y := by
  obtain ⟨l, -, -, rfl⟩ := along_onto (monic_G hm n) (degree_G hm h) y
  rw [along_map, along_map, along_map]
  exact congrArg (along · _ _) ((congrArg (redL h) (embedL_gen hm h)).trans ((zetaL_spec hm h).2.trans (redG_gen hm h).symm))
include h in
theorem le_of_two_pow_L {k : ℕ} (e : (2 : Lam n) ^ k = 0) : n ≤ k := by
  have := along_inj (monic_L n) (degree_L h) (a := fun i => if i = 0 then 2 ^ k else 0) (b := fun _ => 0)
    (by simp [along, e]) 0 (by norm_num)
  simp only [if_true, Nat.zero_mod] at this
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Nat.dvd_of_mod_eq_zero this)
theorem embedL_inj : Function.Injective (embedL hm h) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have : ∀ k, (2 : GR m n) ^ k ∣ y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, rfl⟩ := ih
      by_cases z : redG hm h u = 0
      · rw [pow_succ]; exact mul_dvd_mul_left _ (ker_G hm h z)
      · have unit := ((unit_G hm h u).2 z).map (embedL hm h)
        rw [map_mul, map_pow, map_ofNat, unit.mul_left_eq_zero] at hy
        rw [two_pow_G m (le_of_two_pow_L h hy), zero_mul]; exact dvd_zero _
  simpa [two_pow_G m le_rfl] using this n

theorem two_pow_Z (n : ℕ) : (2 : Zn n) ^ n = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ n)
include h in
theorem exists_evenRoot {θ : Zn n} (e : 2 ∣ θ) : ∃! x, 2 ∣ x ∧ x ^ 2 + x = θ := by
  have nil (y : Zn n) : IsNilpotent y ↔ 2 ∣ y := by
    refine ⟨fun e => by_contra fun ne => ?_, fun ⟨t, e⟩ => ⟨n, by rw [e, mul_pow, two_pow_Z, zero_mul]⟩⟩
    have := nontrivial_Zn h
    refine (unit_of_odd (two_pow_Z n) (a := y) (b := 1) ?_).not_isNilpotent e
    rw [← ZMod.natCast_zmod_val y] at ne ⊢
    rcases Nat.even_or_odd' y.val with ⟨t, e | e⟩ <;> rw [e] at ne ⊢
    · exact absurd ⟨t, by push_cast; rfl⟩ ne
    · exact ⟨t, by push_cast; ring⟩
  have := existsUnique_nilpotent_sub_and_aeval_eq_zero (P := (X ^ 2 + X - C θ : (Zn n)[X])) (x := (0 : Zn n))
    (by simpa [nil] using e) (by simp)
  simpa [nil, sub_eq_zero] using this
include h in
theorem eq_evenRoot {θ x : Zn n} (even : 2 ∣ x) (root : x ^ 2 + x = θ) : x = evenRoot n θ := by
  have e : 2 ∣ θ := root ▸ dvd_add (dvd_pow even two_ne_zero) even
  exact (exists_evenRoot h e).unique ⟨even, root⟩ (Classical.epsilon_spec (exists_evenRoot h e).exists)

theorem galois_holds : Galois := fun n h =>
  ⟨fun _ hl hx => coordsOn_along (monic_L n) (degree_L h) hl hx, fun y => (coordsOn_spec (monic_L n) (degree_L h) y).2.2,
    fun y => by simp [over_iff h], fun y x e => by rw [unit_L h, (over_iff h y x).1 e], nodes_L h, fun _ => exists_evenRoot h,
    fun m hm => ⟨fun _ hl hx => coordsOn_along (monic_G hm n) (degree_G hm h) hl hx,
      fun y => (coordsOn_spec (monic_G hm n) (degree_G hm h) y).2.2, fun y => by simp [overE_iff hm h],
      fun y x e => by rw [unit_G hm h, (overE_iff hm h y x).1 e], fun _ ha _ hb => unit_inG hm ha hb, exists_zetaL hm h,
      embedL hm h, embedL_inj hm h, embedL_eq hm h⟩⟩

end Refine.SeedEngine.Proof
