import Model.Sign.Stock
/-!
# The transform of FIPS 204 by layers, on tables of numbers below q

A table is a function from places to numbers. hat and unhat are the ring isomorphism of FIPS 204, section 7.5;
ntt and intt are Algorithms 41 and 42, layer by layer.
-/
namespace Threshold.Pm
open Lean.Grind Sig Sig.NP Sig.Assemble
open Sig.Stock (brv8 ζ ζ_pow_256)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

/-- The polynomial with the coefficients a 0, …, a 255. -/
def poly (a : Nat → Nat) : Rq := ofInts fun j => a j
/-- Entry k of the transform: the value at ζ^(2 brv8(k) + 1). -/
def hat (a : Rq) (k : Nat) : Nat := (slot ζ (brv8 k) a).val
/-- The polynomial with the transform h. -/
def unhat (h : Nat → Nat) : Rq := interp ζ fun k => (h (brv8 k) : Fq)
/-- ζ^brv8(k) modulo q. -/
def zeta (k : Nat) : Nat := (ζ ^ brv8 k).val

/-- One layer of Algorithm 41, on blocks of 2 len places. -/
def fwdLayer (len : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  if j % (2 * len) < len then (w j + zeta (128 / len + j / (2 * len)) * w (j + len) % 8380417) % 8380417
  else (w (j - len) + 8380417 - zeta (128 / len + j / (2 * len)) * w j % 8380417) % 8380417
/-- One layer of Algorithm 42. -/
def invLayer (len : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  if j % (2 * len) < len then (w j + w (j + len)) % 8380417
  else zeta (256 / len - 1 - j / (2 * len)) * ((w j + 8380417 - w (j - len)) % 8380417) % 8380417
/-- The first l layers. -/
def fwdTo (a : Nat → Nat) : Nat → Nat → Nat
  | 0 => a
  | l + 1 => fwdLayer (128 / 2 ^ l) (fwdTo a l)
def invTo (a : Nat → Nat) : Nat → Nat → Nat
  | 0 => a
  | l + 1 => invLayer (2 ^ l) (invTo a l)
def ntt (a : Nat → Nat) : Nat → Nat := fwdTo a 8
def intt (h : Nat → Nat) (j : Nat) : Nat := 8347681 * invTo h 8 j % 8380417

theorem exp_fwd : ∀ l, l < 8 → ∀ t, t < 256 →
    (2 * brv8 t + 1) * (128 / 2 ^ l) % 512 = brv8 (128 / (128 / 2 ^ l) + t / (2 * (128 / 2 ^ l))) +
      if t % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l then 0 else 256 := by
  simp only [Sig.Stock.brv8_eq]; decide +kernel
theorem exp_inv : ∀ l, l < 8 → ∀ t, t < 256 →
    brv8 (256 / 2 ^ l - 1 - t / (2 * 2 ^ l)) + brv8 (128 / 2 ^ l + t / (2 * 2 ^ l)) = 256 := by
  simp only [Sig.Stock.brv8_eq]; decide +kernel
theorem brv8_brv8 : ∀ k, k < 256 → brv8 k < 256 ∧ brv8 (brv8 k) = k := by decide +kernel
theorem ζ_ord (m : Nat) (h0 : 0 < m) (h1 : m < 256) : ζ ^ (2 * m) ≠ 1 := by
  have all : ∀ m, m < 256 → 0 < m → (ZP.ofNat (powMod (ZP.val ζ) (2 * m) 8380417) : Fq) ≠ 1 := by decide +kernel
  rw [ZP.pow_eq_powMod]; exact all m h1 h0
theorem ne256 : (256 : Fq) ≠ 0 := by decide +kernel

theorem cast_mod (x : Nat) : ((x % 8380417 : Nat) : Fq) = (x : Fq) := ZP.ext (by simp [ZP.val_natCast])
theorem cast_zeta (k : Nat) : ((zeta k : Nat) : Fq) = ζ ^ brv8 k := ZP.natCast_val _
theorem cast_sub {x y : Nat} (h : y ≤ 8380417) : ((x + 8380417 - y : Nat) : Fq) = (x : Fq) - (y : Fq) := by
  have e : ((x + 8380417 - y + y : Nat) : Fq) = (x : Fq) := by
    rw [show x + 8380417 - y + y = x + 8380417 by omega, ← cast_mod, Nat.add_mod_right, cast_mod]
  rw [Semiring.natCast_add] at e; grind
theorem val_cast {x : Nat} (h : x < 8380417) : ((x : Nat) : Fq).val = x := by
  rw [ZP.val_natCast]; exact Nat.mod_eq_of_lt h
theorem zeta_lt (k : Nat) : zeta k < 8380417 := ZP.val_lt _
theorem hat_lt (a : Rq) (k : Nat) : hat a k < 8380417 := ZP.val_lt _
theorem cast_hat (a : Rq) (k : Nat) : ((hat a k : Nat) : Fq) = slot ζ (brv8 k) a := ZP.natCast_val _
theorem coeff_poly (a : Nat → Nat) {j : Nat} (hj : j < 256) : (poly a).coeff j = (a j : Fq) := by
  rw [poly, ofInts, coeff_ofCoeffs _ hj]; exact Ring.intCast_natCast _
theorem coef_poly (a : Nat → Nat) {j : Nat} (hj : j < 256) : coef (poly a) j = (a j % 8380417 : Nat) := by
  rw [poly, coef_ofInts _ hj]; omega
theorem poly_congr {a b : Nat → Nat} (h : ∀ j, j < 256 → a j % 8380417 = b j % 8380417) : poly a = poly b :=
  ofInts_congr fun j hj => by have := h j hj; omega
/-- A table that holds the coefficients of p is p. -/
theorem poly_of_coef {a : Nat → Nat} {p : Rq} (h : ∀ j, j < 256 → (a j : Int) = coef p j) : poly a = p := by
  rw [← ofInts_coef p]; exact ofInts_congr fun j hj => by rw [h j hj]

theorem fwdLayer_lt (len : Nat) (w : Nat → Nat) (j : Nat) : fwdLayer len w j < 8380417 := by
  unfold fwdLayer; split <;> omega
theorem invLayer_lt (len : Nat) (w : Nat → Nat) (j : Nat) : invLayer len w j < 8380417 := by
  unfold invLayer; split <;> omega
theorem cast_fwd (len : Nat) (w : Nat → Nat) (j : Nat) : ((fwdLayer len w j : Nat) : Fq) =
    if j % (2 * len) < len then (w j : Fq) + ζ ^ brv8 (128 / len + j / (2 * len)) * (w (j + len) : Fq)
    else (w (j - len) : Fq) - ζ ^ brv8 (128 / len + j / (2 * len)) * (w j : Fq) := by
  unfold fwdLayer; split
  · rw [cast_mod, Semiring.natCast_add, cast_mod, Semiring.natCast_mul, cast_zeta]
  · rw [cast_mod, cast_sub (by omega), cast_mod, Semiring.natCast_mul, cast_zeta]
theorem cast_inv (len : Nat) (w : Nat → Nat) (j : Nat) (h : w (j - len) ≤ 8380417) : ((invLayer len w j : Nat) : Fq) =
    if j % (2 * len) < len then (w j : Fq) + (w (j + len) : Fq)
    else ζ ^ brv8 (256 / len - 1 - j / (2 * len)) * ((w j : Fq) - (w (j - len) : Fq)) := by
  unfold invLayer; split
  · rw [cast_mod, Semiring.natCast_add]
  · rw [cast_mod, Semiring.natCast_mul, cast_zeta, cast_mod, cast_sub h]

/-- The block of m places that holds place t, as a polynomial at x. -/
def blockAt (x : Fq) (t m : Nat) (w : Nat → Nat) : Fq := sumTo m fun i => (w (m * (t / m) + i) : Fq) * x ^ i

theorem block_fwd {l t : Nat} (hl : l < 8) (ht : t < 256) (w : Nat → Nat) :
    blockAt (ζ ^ (2 * brv8 t + 1)) t (128 / 2 ^ l) (fwdLayer (128 / 2 ^ l) w) =
      blockAt (ζ ^ (2 * brv8 t + 1)) t (2 * (128 / 2 ^ l)) w := by
  have e2 := exp_fwd l hl t ht
  have hx := pow_mod ζ_pow_256 ((2 * brv8 t + 1) * (128 / 2 ^ l))
  rw [e2, pow_mul', Semiring.pow_add] at hx
  generalize ζ ^ (2 * brv8 t + 1) = x at *
  have hlen : 128 / 2 ^ l ∈ [128, 64, 32, 16, 8, 4, 2, 1] := by
    have : ∀ l, l < 8 → 128 / 2 ^ l ∈ [128, 64, 32, 16, 8, 4, 2, 1] := by decide
    exact this l hl
  generalize 128 / 2 ^ l = len at *
  have ix : ∀ i, i < len → (len * (t / len) + i) / (2 * len) = t / (2 * len) ∧
      (t % (2 * len) < len → (len * (t / len) + i) % (2 * len) < len ∧ len * (t / len) = 2 * len * (t / (2 * len))) ∧
      (¬ t % (2 * len) < len → ¬ (len * (t / len) + i) % (2 * len) < len ∧ len * (t / len) = 2 * len * (t / (2 * len)) + len) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro i hi; omega)
  rw [blockAt, blockAt]
  generalize hs : 2 * len * (t / (2 * len)) = s at *
  rw [Nat.two_mul len, sumTo_split, ← sumTo_add]
  refine sumTo_congr fun i hi => ?_
  obtain ⟨i2, i3, i4⟩ := ix i hi
  rw [cast_fwd, i2, Semiring.pow_add, ← hx]
  by_cases c : t % (2 * len) < len
  · rw [if_pos (i3 c).1, if_pos c, (i3 c).2, Semiring.pow_zero, show s + i + len = s + (len + i) by omega]; grind
  · rw [if_neg (i4 c).1, if_neg c, (i4 c).2, ζ_pow_256, show s + len + i - len = s + i by omega, Nat.add_assoc]; grind

theorem block_to (a : Nat → Nat) {t : Nat} (ht : t < 256) (l : Nat) (hl : l ≤ 8) :
    blockAt (ζ ^ (2 * brv8 t + 1)) t (256 / 2 ^ l) (fwdTo a l) = blockAt (ζ ^ (2 * brv8 t + 1)) t 256 a := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have e : ∀ l, l < 8 → 256 / 2 ^ (l + 1) = 128 / 2 ^ l ∧ 2 * (128 / 2 ^ l) = 256 / 2 ^ l := by decide
    rw [(e l hl).1, fwdTo, block_fwd hl ht, (e l hl).2, ih (by omega)]

/-- **Algorithm 41 evaluates at the roots.** -/
theorem ntt_eq (a : Nat → Nat) {t : Nat} (ht : t < 256) : ntt a t = hat (poly a) t := by
  have h := block_to a ht 8 (Nat.le_refl _)
  have e : blockAt (ζ ^ (2 * brv8 t + 1)) t (256 / 2 ^ 8) (fwdTo a 8) = (ntt a t : Fq) := by
    show blockAt _ t 1 _ = _
    rw [blockAt, sumTo_succ, sumTo_zero, Nat.div_one, Nat.one_mul, Nat.add_zero, Semiring.pow_zero, ntt]; grind
  have l : ntt a t < 8380417 := fwdLayer_lt ..
  rw [hat, slot, eval, ← val_cast l, ← e, h, blockAt]
  exact congrArg ZP.val (sumTo_congr fun i hi => by rw [coeff_poly _ hi, show 256 * (t / 256) + i = i by omega])

theorem inv_fwd {l : Nat} (hl : l < 8) {k : Fq} {u w : Nat → Nat} (hb : ∀ i, i < 256 → u i ≤ 8380417)
    (hu : ∀ i, i < 256 → (u i : Fq) = k * (fwdLayer (2 ^ l) w i : Nat)) :
    ∀ i, i < 256 → ((invLayer (2 ^ l) u i : Nat) : Fq) = 2 * k * (w i : Fq) := by
  intro i hi
  have e2 := exp_inv l hl i hi
  have hlen : 2 ^ l ∈ [128, 64, 32, 16, 8, 4, 2, 1] := by
    have : ∀ l, l < 8 → 2 ^ l ∈ [128, 64, 32, 16, 8, 4, 2, 1] := by decide
    exact this l hl
  generalize 2 ^ l = len at *
  have hz : ζ ^ brv8 (256 / len - 1 - i / (2 * len)) * ζ ^ brv8 (128 / len + i / (2 * len)) = -1 := by
    rw [← Semiring.pow_add, e2, ζ_pow_256]
  have ix : (i % (2 * len) < len → i + len < 256 ∧ ¬ (i + len) % (2 * len) < len ∧ (i + len) / (2 * len) = i / (2 * len)) ∧
      (¬ i % (2 * len) < len → i - len + len = i ∧ (i - len) % (2 * len) < len ∧ (i - len) / (2 * len) = i / (2 * len)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
    rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [cast_inv _ _ _ (hb _ (by omega))]
  by_cases c : i % (2 * len) < len
  · obtain ⟨a1, a2, a3⟩ := ix.1 c
    rw [if_pos c, hu _ hi, hu _ a1, cast_fwd, cast_fwd, if_pos c, if_neg a2, a3, Nat.add_sub_cancel]; grind
  · obtain ⟨a1, a2, a3⟩ := ix.2 c
    rw [if_neg c, hu _ hi, hu _ (by omega), cast_fwd, cast_fwd, if_neg c, if_pos a2, a3, a1]; grind

theorem inv_to (a h : Nat → Nat) (hb : ∀ i, i < 256 → h i ≤ 8380417) (hh : ∀ i, i < 256 → (h i : Fq) = (ntt a i : Nat))
    (l : Nat) (hl : l ≤ 8) : ∀ i, i < 256 → invTo h l i ≤ 8380417 ∧ ((invTo h l i : Nat) : Fq) = 2 ^ l * (fwdTo a (8 - l) i : Nat) := by
  induction l with
  | zero => intro i hi; exact ⟨hb i hi, by rw [invTo, hh i hi, Semiring.pow_zero, Semiring.one_mul]; rfl⟩
  | succ l ih =>
    intro i hi
    have e : ∀ l, l < 8 → 8 - l = 8 - (l + 1) + 1 ∧ 128 / 2 ^ (8 - (l + 1)) = 2 ^ l := by decide
    refine ⟨Nat.le_of_lt (invLayer_lt ..), ?_⟩
    rw [invTo, inv_fwd (k := 2 ^ l) (w := fwdTo a (8 - (l + 1))) hl (fun i hi => (ih (by omega) i hi).1)
      (fun i hi => by rw [(ih (by omega) i hi).2, (e l hl).1, fwdTo, (e l hl).2]) i hi, Semiring.pow_succ]
    grind

theorem hat_unhat (h : Nat → Nat) {k : Nat} (hk : k < 256) : hat (unhat h) k = h k % 8380417 := by
  rw [hat, unhat, slot_interp ζ_pow_256 ζ_ord ne256 _ (brv8_brv8 k hk).1, (brv8_brv8 k hk).2, ZP.val_natCast]
theorem ext_hat {a b : Rq} (h : ∀ k, k < 256 → hat a k = hat b k) : a = b :=
  ext_slot ζ_pow_256 ζ_ord ne256 fun k hk => by
    have := h _ (brv8_brv8 k hk).1
    rw [hat, hat, (brv8_brv8 k hk).2] at this; exact ZP.ext this
theorem unhat_of {h : Nat → Nat} {a : Rq} (e : ∀ k, k < 256 → h k % 8380417 = hat a k) : unhat h = a :=
  ext_hat fun k hk => by rw [hat_unhat _ hk, e k hk]
theorem unhat_hat (a : Rq) : unhat (hat a) = a := unhat_of fun k _ => Nat.mod_eq_of_lt (hat_lt a k)

/-- **Algorithm 42 interpolates.** -/
theorem intt_eq (h : Nat → Nat) (hb : ∀ i, i < 256 → h i ≤ 8380417) {j : Nat} (hj : j < 256) :
    (intt h j : Int) = coef (unhat h) j := by
  have p : poly (fun j => (coef (unhat h) j).toNat) = unhat h :=
    poly_of_coef fun j _ => by have := coef_range (unhat h) j; omega
  have e := (inv_to (fun j => (coef (unhat h) j).toNat) h hb
    (fun i hi => by rw [ntt_eq _ hi, p, hat_unhat _ hi, cast_mod]) 8 (Nat.le_refl _) j hj).2
  have c : ((8347681 : Nat) : Fq) * 2 ^ 8 = 1 := by decide +kernel
  have r := coef_range (unhat h) j
  have e' : ((intt h j : Nat) : Fq) = (((coef (unhat h) j).toNat : Nat) : Fq) := by
    rw [intt, cast_mod, Semiring.natCast_mul, e, ← Semiring.mul_assoc, c, Semiring.one_mul]; rfl
  have := congrArg ZP.val e'
  rw [val_cast (by unfold intt; omega), val_cast (by omega)] at this
  omega

theorem hat_add (a b : Rq) (k : Nat) : hat (a + b) k = (hat a k + hat b k) % 8380417 := by
  rw [hat, (isHom_slot ζ_pow_256 _).map_add, ZP.val_add]; rfl
theorem hat_mul (a b : Rq) (k : Nat) : hat (a * b) k = hat a k * hat b k % 8380417 := by
  rw [hat, (isHom_slot ζ_pow_256 _).map_mul, ZP.val_mul]; rfl
theorem hat_sub (a b : Rq) (k : Nat) : hat (a - b) k = (hat a k + 8380417 - hat b k) % 8380417 := by
  have := hat_lt b k
  rw [← ZP.val_natCast (p := 8380417), cast_sub (by omega), cast_hat, cast_hat, hat, (isHom_slot ζ_pow_256 _).map_sub]
/-- A row of the product A y, on transforms. -/
theorem hat_matVec (A : Nat → Nat → Rq) (y : Nat → Rq) (r k : Nat) : hat (matVec A y r) k =
    (hat (A r 0) k * hat (y 0) k + hat (A r 1) k * hat (y 1) k + hat (A r 2) k * hat (y 2) k + hat (A r 3) k * hat (y 3) k +
      hat (A r 4) k * hat (y 4) k + hat (A r 5) k * hat (y 5) k + hat (A r 6) k * hat (y 6) k) % 8380417 := by
  have z : hat 0 k = 0 := by rw [hat, (isHom_slot ζ_pow_256 _).map_zero, ZP.val_zero]
  simp only [matVec, sumTo_succ, sumTo_zero, hat_add, hat_mul, z, Nat.mod_add_mod, Nat.add_mod_mod, Nat.zero_add]
end Threshold.Pm
