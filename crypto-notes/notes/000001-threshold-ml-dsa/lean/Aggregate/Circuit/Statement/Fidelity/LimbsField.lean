import Aggregate.Circuit.Statement.Fidelity.LimbsMeaning
/-! # Machine limbs as the field E_4: proofs

This module proves that the limb representation of the code, four 64-bit words read lowest first, is the field E_4 of
section 1 of specs/aggregate-proof-system.md. The map `emb` sends a limb tuple to the sum of its words times the
powers of Y. The module shows that `emb` is bijective and carries zero, one, sum, product and inverse to
those of E_4. It then gives the limb type its field structure, a ring isomorphism with E_4 and an algebra structure
over K. -/

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields Polynomial
open Aggregate.Circuit (xK fKn ev ev_xK ev_xor ev_two_mul ev_two_mul_add_one)

/-- `wd x` reads a 64-bit machine word `x` as an element of K. Bit i of `x` is the coefficient of X^i. -/
noncomputable def wd (x : UInt64) : K := word x.toNat

theorem wd_ev (x : UInt64) : wd x = ev xK x.toNat := word_eq_ev x.toNat_lt

theorem word_mod (n : ℕ) : word (n % 2 ^ 64) = word n := by
  unfold word
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.1 hk]

theorem twoK : (2 : K) = 0 := by
  have := words.2.2.1
  exact CharTwo.two_eq_zero

theorem wd_xor (x y : UInt64) : wd (x ^^^ y) = wd x + wd y := by
  have := words.2.2.1
  rw [wd_ev, wd_ev, wd_ev, UInt64.toNat_xor, ev_xor]

@[simp] theorem wd_zero : wd 0 = 0 := by rw [wd_ev]; simp
@[simp] theorem wd_one : wd 1 = 1 := by rw [wd_ev]; simp

theorem wd_three : wd 3 = xK + 1 := by
  rw [wd_ev]
  have : (3 : UInt64).toNat = 2 * 1 + 1 := by decide
  rw [this, ev_two_mul_add_one]; simp [add_comm]

theorem wd_injective : Function.Injective wd := fun x y h =>
  UInt64.toNat_inj.1 (word_injOn x.toNat_lt y.toNat_lt h)

theorem xt_nat (s : UInt64) :
    (xt s).toNat = if s.toNat < 2 ^ 63 then 2 * s.toNat else (2 * s.toNat) ^^^ fKn := by
  have hs := s.toNat_lt
  have h1 : (s <<< 1).toNat = 2 * s.toNat % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq, mul_comm]
  have h2 : (s >>> 63).toNat = s.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have h3 : s >>> 63 = 1 ↔ ¬ s.toNat < 2 ^ 63 := by
    rw [← UInt64.toNat_inj, h2]
    have : (1 : UInt64).toNat = 1 := by decide
    omega
  unfold xt
  rw [UInt64.toNat_xor, h1]
  by_cases h : s.toNat < 2 ^ 63
  · rw [if_neg (fun e => h3.1 e h), if_pos h, Nat.mod_eq_of_lt (by omega)]; simp
  · rw [if_pos (h3.2 h), if_neg h]
    have e : 2 * s.toNat = 2 ^ 64 ^^^ (2 * s.toNat % 2 ^ 64) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      rcases lt_trichotomy i 64 with hi | rfl | hi
      · simp [hi, hi.ne']
      · have : (2 * s.toNat).testBit 64 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp [this]
      · have : (2 * s.toNat).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 * s.toNat < 2 ^ 65)
            (Nat.pow_le_pow_right (by norm_num) hi))
        simp [this, hi.ne, not_lt.2 hi.le]
    have f : fKn = 2 ^ 64 ^^^ (0x1b : UInt64).toNat := by decide +kernel
    generalize 2 * s.toNat % 2 ^ 64 = m at e ⊢
    rw [e, f, Nat.xor_comm (2 ^ 64) m, Nat.xor_assoc, ← Nat.xor_assoc (2 ^ 64), Nat.xor_self,
      Nat.zero_xor]

theorem wd_xt (s : UInt64) : wd (xt s) = xK * wd s := by
  have := words.2.2.1
  rw [wd_ev, wd_ev, xt_nat]
  split_ifs
  · rw [ev_two_mul]
  · rw [ev_xor, ev_two_mul, ev_xK, add_zero]

theorem half_nat (y : UInt64) : (y >>> 1).toNat = y.toNat / 2 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem wd_half (y : UInt64) : wd y = (if y &&& 1 = 1 then (1 : K) else 0) + xK * wd (y >>> 1) := by
  have h : y &&& 1 = 1 ↔ y.toNat % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and]
    have : (1 : UInt64).toNat = 1 := by decide
    rw [this, Nat.and_one_is_mod]
  rw [wd_ev, wd_ev, half_nat]
  by_cases e : y.toNat % 2 = 1
  · rw [if_pos (h.2 e), ← ev_two_mul_add_one]; congr 1; omega
  · rw [if_neg (fun a => e (h.1 a)), zero_add, ← ev_two_mul]; congr 1; omega

theorem wd_kgo : ∀ (n : ℕ) (s y r : UInt64), y.toNat < 2 ^ n → wd (kgo n s y r) = wd r + wd s * wd y
  | 0, s, y, r, h => by
    have : y = 0 := UInt64.toNat_inj.1 (by simpa using h)
    simp [kgo, this]
  | n + 1, s, y, r, h => by
    rw [kgo]
    split_ifs with h0 h1
    · simp [h0]
    · rw [wd_kgo n _ _ _ (by rw [half_nat]; omega), wd_xor, wd_xt, wd_half y, if_pos h1]; ring
    · rw [wd_kgo n _ _ _ (by rw [half_nat]; omega), wd_xt, wd_half y, if_neg h1]; ring

theorem wd_kmul (x y : UInt64) : wd (kmul x y) = wd x * wd y := by
  unfold kmul
  split_ifs with h
  · simp [h]
  · rw [wd_kgo 64 _ _ _ y.toNat_lt]; simp

theorem emb_eq (p : Q) : emb p = algebraMap K E4 (wd p.a) + algebraMap K E4 (wd p.b) * Y +
    algebraMap K E4 (wd p.c) * Y ^ 2 + algebraMap K E4 (wd p.d) * Y ^ 3 := rfl

theorem emb_add' (p q : Q) : emb (p.add q) = emb p + emb q := by
  simp only [emb_eq, Q.add, wd_xor, map_add]; ring

theorem emb_add (p q : Q) : emb (p + q) = emb p + emb q := emb_add' p q

theorem emb_zero : emb 0 = 0 := by
  show emb ⟨0, 0, 0, 0⟩ = 0
  simp [emb_eq]

theorem emb_one : emb 1 = 1 := by
  show emb ⟨1, 0, 0, 0⟩ = 1
  simp [emb_eq]

theorem emb_k (p : Q) (k : UInt64) : emb (p.k k) = emb p * algebraMap K E4 (wd k) := by
  simp only [emb_eq, Q.k, wd_kmul, map_mul]; ring

theorem emb_y (p : Q) : emb p.y = emb p * Y := by
  have two : (2 : E4) = 0 := CharTwo.two_eq_zero
  simp only [emb_eq, Q.y, wd_xor, wd_kmul, wd_three, map_add, map_mul, map_one]
  linear_combination algebraMap K E4 (wd p.d) * Y_root - algebraMap K E4 (wd p.d) * Y ^ 4 * two

theorem low_iff' (p : Q) : p.low = true ↔ p.b = 0 ∧ p.c = 0 ∧ p.d = 0 := by
  simp [Q.low, and_assoc]

theorem emb_mul (p q : Q) : emb (p * q) = emb p * emb q := by
  show emb (Q.mul p q) = _
  unfold Q.mul
  split_ifs with h
  · obtain ⟨hb, hc, hd⟩ := (low_iff' q).1 h
    rw [emb_k, emb_eq q, hb, hc, hd]; simp
  · simp only [emb_add', emb_k, emb_y]
    rw [emb_eq q]; ring

theorem limbs_free {a b c d : K} (h : algebraMap K E4 a + algebraMap K E4 b * Y +
    algebraMap K E4 c * Y ^ 2 + algebraMap K E4 d * Y ^ 3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hq : AdjoinRoot.mk mod4 (C a + C b * X + C c * X ^ 2 + C d * X ^ 3) = 0 := by
    rw [← h]; simp [Y, AdjoinRoot.algebraMap_eq]
  have hz : (C a + C b * X + C c * X ^ 2 + C d * X ^ 3 : K[X]) = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.1 hq) ?_
    have h4 : mod4.natDegree = 4 := by unfold mod4; compute_degree!
    rw [h4]
    exact lt_of_le_of_lt (by compute_degree) (by norm_num : 3 < 4)
  have e := fun n => congrArg (fun q => q.coeff n) hz
  exact ⟨by simpa using e 0, by simpa [coeff_X, coeff_C] using e 1,
    by simpa [coeff_X, coeff_C] using e 2, by simpa [coeff_X, coeff_C] using e 3⟩

theorem emb_eq_zero (p : Q) : emb p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ emb_zero⟩
  obtain ⟨a, b, c, d⟩ := limbs_free (emb_eq p ▸ h)
  have z : ∀ x, wd x = 0 → x = 0 := fun x hx => wd_injective (hx.trans wd_zero.symm)
  cases p
  show _ = Q.mk 0 0 0 0
  simp only [Q.mk.injEq]
  exact ⟨z _ a, z _ b, z _ c, z _ d⟩

theorem emb_injective : Function.Injective emb := by
  intro p q h
  have two : (2 : E4) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, b, c, d⟩ := limbs_free (a := wd p.a - wd q.a) (b := wd p.b - wd q.b)
    (c := wd p.c - wd q.c) (d := wd p.d - wd q.d) (by
      rw [emb_eq, emb_eq] at h
      simp only [map_sub]; linear_combination h)
  cases p; cases q
  simp only [Q.mk.injEq]
  exact ⟨wd_injective (sub_eq_zero.1 a), wd_injective (sub_eq_zero.1 b),
    wd_injective (sub_eq_zero.1 c), wd_injective (sub_eq_zero.1 d)⟩

theorem wd_toUInt64 (n : ℕ) : wd n.toUInt64 = word n := by
  rw [wd, ← word_mod n]; simp

theorem emb_of4 (a b c d : ℕ) : emb (Q.of4 a b c d) = of4 a b c d := by
  simp only [emb_eq, Q.of4, wd_toUInt64, of4]

theorem emb_surjective : Function.Surjective emb := by
  intro e
  have s : ∀ k : K, ∃ n, word n = k := fun k =>
    (word_bijOn.surjOn (Set.mem_univ k)).imp fun _ h => h.2
  choose f hf using s
  refine ⟨Q.of4 (f (limb4 e 0)) (f (limb4 e 1)) (f (limb4 e 2)) (f (limb4 e 3)), ?_⟩
  rw [emb_of4, of4, hf, hf, hf, hf, ← limbs4]

theorem emb_yPow : ∀ i, emb (Q.yPow i) = Y ^ i
  | 0 => by rw [Q.yPow, emb_one, pow_zero]
  | i + 1 => by rw [Q.yPow, emb_y, emb_yPow i, pow_succ]

theorem low_iff (p : Q) : p.low = true ↔ ∃ k : K, emb p = algebraMap K E4 k := by
  rw [low_iff']
  refine ⟨fun ⟨b, c, d⟩ => ⟨wd p.a, by rw [emb_eq, b, c, d]; simp⟩, fun ⟨k, h⟩ => ?_⟩
  obtain ⟨-, b, c, d⟩ := limbs_free (a := wd p.a - k) (b := wd p.b) (c := wd p.c) (d := wd p.d) (by
    rw [emb_eq] at h
    simp only [map_sub]; linear_combination h)
  have z : ∀ x, wd x = 0 → x = 0 := fun x hx => wd_injective (hx.trans wd_zero.symm)
  exact ⟨z _ b, z _ c, z _ d⟩

theorem emb_frob : ∀ (n : ℕ) (p : Q), emb (p.frob n) = emb p ^ 2 ^ n
  | 0, p => by simp [Q.frob]
  | n + 1, p => by rw [Q.frob, emb_frob n, emb_mul, ← sq, ← pow_mul, ← pow_succ']

theorem emb_invGo : ∀ (n : ℕ) (p r : Q), emb (Q.invGo n p r) * emb p ^ 2 = emb r * emb p ^ 2 ^ (n + 1)
  | 0, p, r => by simp [Q.invGo]
  | n + 1, p, r => by
    have ih := emb_invGo n (p * p) (r * (p * p))
    rw [Q.invGo]
    simp only [emb_mul] at ih
    by_cases h : emb p = 0
    · simp [h]
    · refine mul_right_cancel₀ (pow_ne_zero 2 h) ?_
      have e : (emb p * emb p) ^ 2 ^ (n + 1) = emb p ^ 2 ^ (n + 1 + 1) := by
        rw [← sq, ← pow_mul, ← pow_succ']
      rw [e] at ih
      linear_combination ih

theorem pow_card (e : E4) : e ^ 2 ^ 256 = e := by
  have : Finite E4 := Nat.finite_of_card_ne_zero (by rw [card_E4]; positivity)
  let := Fintype.ofFinite E4
  rw [← card_E4, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card e

theorem invGo_zero (n : ℕ) (p r : Q) (h : emb r = 0) : emb (Q.invGo n p r) = 0 := by
  induction n generalizing p r with
  | zero => rw [Q.invGo]; exact h
  | succ n ih => rw [Q.invGo]; exact ih _ _ (by rw [emb_mul, h, zero_mul])

theorem emb_inv (p : Q) : emb p.inv = (emb p)⁻¹ := by
  by_cases h : emb p = 0
  · rw [h, inv_zero, Q.inv, show 255 = 254 + 1 from rfl, Q.invGo]
    exact invGo_zero 254 _ _ (by simp [emb_mul, h])
  · have e := emb_invGo 255 p 1
    rw [emb_one, one_mul, pow_card] at e
    refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ h ?_)
    rw [one_mul, mul_assoc, ← sq]; exact e

theorem limbs_ops : OpsStmt := by
  refine ⟨fun p => by simp [ops, emb_eq_zero], low_iff, fun n => ?_, emb_yPow, emb_of4⟩
  have : word 0 = 0 := by simp [word]
  simp [ops, emb_of4, of4, this]

instance : Neg Q := ⟨id⟩
instance : Inv Q := ⟨Q.inv⟩

instance : Field Q :=
  Field.ofMinimalAxioms Q
    (fun a b c => emb_injective (by simp only [emb_add, add_assoc]))
    (fun a => emb_injective (by rw [emb_add, emb_zero, zero_add]))
    (fun a => emb_injective (by
      show emb (a + a) = _
      rw [emb_add, emb_zero, CharTwo.add_self_eq_zero]))
    (fun a b c => emb_injective (by simp only [emb_mul, mul_assoc]))
    (fun a b => emb_injective (by simp only [emb_mul, mul_comm]))
    (fun a => emb_injective (by rw [emb_mul, emb_one, one_mul]))
    (fun a h => emb_injective (by
      show emb (a * a.inv) = _
      rw [emb_mul, emb_inv, emb_one, mul_inv_cancel₀ (fun e => h ((emb_eq_zero a).1 e))]))
    (emb_injective (by
      show emb (Q.inv 0) = _
      rw [emb_inv, emb_zero, inv_zero]))
    (fun a b c => emb_injective (by simp only [emb_mul, emb_add, mul_add]))
    ⟨0, 1, by decide⟩

/-- `embEquiv` is the map `emb` from four machine limbs to E_4 as an isomorphism of rings. The map is bijective. It
carries the limbwise sum and the code's product on `Q` to the sum and product of E_4. -/
noncomputable def embEquiv : Q ≃+* E4 :=
  { Equiv.ofBijective emb ⟨emb_injective, emb_surjective⟩ with map_mul' := emb_mul, map_add' := emb_add }

noncomputable instance : Algebra K Q :=
  ((embEquiv.symm : E4 →+* Q).comp (algebraMap K E4)).toAlgebra

theorem emb_algebraMap (k : K) : emb (algebraMap K Q k) = algebraMap K E4 k :=
  embEquiv.apply_symm_apply _

/-- `embAlg` is the map `emb` from four machine limbs to E_4 as a homomorphism of algebras over K. An element of K sits in
the lowest limb of `Q`, with the other three limbs zero. The map sends it to the same element of K inside E_4. -/
noncomputable def embAlg : Q →ₐ[K] E4 :=
  { (embEquiv : Q →+* E4) with commutes' := emb_algebraMap }

@[simp] theorem embAlg_apply (p : Q) : embAlg p = emb p := rfl

theorem algebraMap_word (x : UInt64) : algebraMap K Q (wd x) = ⟨x, 0, 0, 0⟩ :=
  emb_injective (by rw [emb_algebraMap, emb_eq]; simp)

instance : CharP Q 2 := (embEquiv : Q →+* E4).charP (fun _ _ h => emb_injective h) 2

end Aggregate.Iop.Fidelity
