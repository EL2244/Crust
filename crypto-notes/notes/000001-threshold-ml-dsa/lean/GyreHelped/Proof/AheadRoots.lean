import GyreHelped.Proof.AheadDraw
import GyreHelped.Proof.AheadRange
/-! # Ahead: codes and roots

Small facts that the bijection of draws in the proof of Ahead uses: how flipping the sign of a coin flips its bit, how
multiplying a coin by `ω` turns its trit, canonical square roots within a square class, and the codes between bits and
numbers. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators

/-! ## Bits and trits of coins -/

theorem two_ne_zero_q : (2 : Fq) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h)
  norm_num [q] at this

/-- The coin `-a` gives the other bit. -/
theorem decide_neg_eq {a β : Fq} (ha : a ≠ 0) (hβ : β ^ 2 = a ^ 2) : decide (-a = β) = !decide (a = β) := by
  have h2 : a ≠ -a := fun e => ha (by
    have : (2 : Fq) * a = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero_q)
  have : β = a ∨ β = -a := by
    have : (β - a) * (β + a) = 0 := by linear_combination hβ
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  rcases this with rfl | rfl
  · simp [h2.symm]
  · simp [h2]

/-- The three cube roots of a nonzero cube. -/
theorem cube_roots {ω x c : Fq} (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hx : x ^ 3 = c ^ 3) :
    x = c ∨ x = ω * c ∨ x = ω ^ 2 * c := by
  have hs : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have : (x - c) * (x - ω * c) * (x - ω ^ 2 * c) = 0 := by linear_combination hx - c * x ^ 2 * hs + c ^ 2 * x * hs + (c ^ 2 * x - c ^ 3) * h3
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (by linear_combination h))
  · exact Or.inr (Or.inr (by linear_combination h))

/-- The digit of a cube root `x` of `c³` against the named root `c`: `1` for `c`, `2` for `ω c`, `0` for `ω² c`. -/
def digitOf (ω c x : Fq) : ZMod 3 := if x = c then 1 else if x = ω * c then 2 else 0

/-- Multiplying a cube root by `ω` adds one to its digit. -/
theorem digitOf_mul {ω x c : Fq} (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hc : c ≠ 0) (hx : x ^ 3 = c ^ 3) :
    digitOf ω c (ω * x) = digitOf ω c x + 1 := by
  have hω0 : ω ≠ 0 := fun e => by simp [e] at h3
  have hω2 : ω ^ 2 ≠ 1 := fun e => h1 (by
    have : ω = ω ^ 3 * (ω ^ 2)⁻¹ := by field_simp
    rw [this, h3, e]; simp)
  have ne1 : ω * c ≠ c := fun e => h1 (mul_right_cancel₀ hc (by rw [e, one_mul]))
  have ne2 : ω ^ 2 * c ≠ c := fun e => hω2 (mul_right_cancel₀ hc (by rw [e, one_mul]))
  have ne3 : ω ^ 2 * c ≠ ω * c := fun e => h1 (mul_left_cancel₀ hω0 (mul_right_cancel₀ hc (by
    rw [mul_one]; linear_combination e)))
  rcases cube_roots h3 h1 hx with rfl | rfl | rfl
  · rw [digitOf, if_neg ne1, if_pos rfl, digitOf, if_pos rfl]; decide
  · have : ω * (ω * c) = ω ^ 2 * c := by ring
    rw [this, digitOf, if_neg ne2, if_neg ne3, digitOf, if_neg ne1, if_pos rfl]; decide
  · have : ω * (ω ^ 2 * c) = c := by linear_combination c * h3
    rw [this, digitOf, if_pos rfl, digitOf, if_neg ne2, if_neg ne3]; decide

theorem digitOf_pow {ω x c : Fq} (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) (hc : c ≠ 0) (hx : x ^ 3 = c ^ 3) (k : ℕ) :
    digitOf ω c (ω ^ k * x) = digitOf ω c x + (k : ZMod 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (ω ^ k * x) ^ 3 = c ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, h3, one_pow, one_mul, hx]
    rw [pow_succ, mul_comm (ω ^ k) ω, mul_assoc, digitOf_mul h3 h1 hc hk, ih]
    push_cast; ring

/-! ## Square classes and canonical roots -/

theorem five_nonsquare : ¬ IsSquare (5 : Fq) := by
  have h : jacobiSym 5 q = -1 := by norm_num [q]
  have := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.1 h
  simpa using this

theorem five_ne_zero_q : (5 : Fq) ≠ 0 := fun e => five_nonsquare (by rw [e]; exact ⟨0, by ring⟩)

theorem isSquare_five_mul {x : Fq} (hx : x ≠ 0) : IsSquare (5 * x) ↔ ¬ IsSquare x := by
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero five_ne_zero_q hx), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 five_nonsquare]
  by_cases sx : IsSquare x
  · rw [(quadraticChar_one_iff_isSquare hx).2 sx]
    exact ⟨fun h => by norm_num at h, fun h => absurd sx h⟩
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 sx]
    exact ⟨fun _ => sx, fun _ => by norm_num⟩

/-- The class of a nonzero element: `1` for a square, the non-square `5` otherwise. -/
def cls (x : Fq) : Fq := if IsSquare x then 1 else 5

theorem exists_rt {x : Fq} (hx : x ≠ 0) : ∃ r : Fqˣ, x = cls x * (r : Fq) ^ 2 := by
  by_cases sx : IsSquare x
  · obtain ⟨r, hr⟩ := sx
    have hr0 : r ≠ 0 := fun e => hx (by rw [hr, e, mul_zero])
    refine ⟨Units.mk0 r hr0, ?_⟩
    rw [cls, if_pos ⟨r, hr⟩, Units.val_mk0, hr]
    ring
  · obtain ⟨w, hw, e⟩ := RangeTest.exists_sq_factor five_ne_zero_q hx ⟨fun h => absurd h five_nonsquare, fun h => absurd h sx⟩
    refine ⟨Units.mk0 w hw, ?_⟩
    rw [cls, if_neg sx, Units.val_mk0, e]
    ring

/-- A canonical root within the class: `x = cls x · (rt x)²` for `x ≠ 0`. -/
def rt (x : Fq) : Fqˣ := if h : x ≠ 0 then Classical.choose (exists_rt h) else 1

theorem rt_spec {x : Fq} (hx : x ≠ 0) : x = cls x * (rt x : Fq) ^ 2 := by
  rw [rt, dif_pos hx]; exact Classical.choose_spec (exists_rt hx)

/-! ## The character test -/

/-- The factor `2 (±β) + 3 β` over `β`: `5` for the bit one and `1` for the bit zero. -/
def kappa (b : Bool) : Fq := if b then 5 else 1

theorem test_eq (φ τ β : Fq) (b : Bool) :
    φ * τ ^ 2 * (2 * (if b then β else -β) + 3 * β) = φ * kappa b * τ ^ 2 * β := by
  cases b
  · rw [kappa, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; ring
  · rw [kappa, if_pos rfl, if_pos rfl]; ring

/-- The bit that keeps the class of `φ κ(b)` when `φ` becomes `φ'`. -/
def newBit (φ φ' : Fq) (b : Bool) : Bool := if (IsSquare φ ↔ IsSquare φ') then b else !b

theorem newBit_newBit (φ φ' : Fq) (b : Bool) : newBit φ' φ (newBit φ φ' b) = b := by
  unfold newBit
  by_cases h : (IsSquare φ ↔ IsSquare φ')
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun e => h e.symm), Bool.not_not]

theorem kappa_ne_zero (b : Bool) : kappa b ≠ 0 := by
  cases b
  · rw [kappa, if_neg Bool.false_ne_true]; exact one_ne_zero
  · rw [kappa, if_pos rfl]; exact five_ne_zero_q

theorem isSquare_kappa_false (φ : Fq) : IsSquare (φ * kappa false) ↔ IsSquare φ := by
  rw [kappa, if_neg Bool.false_ne_true, mul_one]

theorem isSquare_kappa_true {φ : Fq} (hφ : φ ≠ 0) : IsSquare (φ * kappa true) ↔ ¬ IsSquare φ := by
  rw [kappa, if_pos rfl, mul_comm, isSquare_five_mul hφ]

theorem cls_congr {x y : Fq} (h : IsSquare x ↔ IsSquare y) : cls x = cls y := by
  unfold cls
  by_cases hx : IsSquare x
  · rw [if_pos hx, if_pos (h.1 hx)]
  · rw [if_neg hx, if_neg (mt h.2 hx)]

theorem cls_newBit {φ φ' : Fq} (hφ : φ ≠ 0) (hφ' : φ' ≠ 0) (b : Bool) :
    cls (φ' * kappa (newBit φ φ' b)) = cls (φ * kappa b) := by
  apply cls_congr
  unfold newBit
  by_cases h : (IsSquare φ ↔ IsSquare φ') <;> cases b
  · rw [if_pos h, isSquare_kappa_false, isSquare_kappa_false]; exact h.symm
  · rw [if_pos h, isSquare_kappa_true hφ, isSquare_kappa_true hφ']; exact not_congr h.symm
  · rw [if_neg h, Bool.not_false, isSquare_kappa_true hφ', isSquare_kappa_false]; tauto
  · rw [if_neg h, Bool.not_true, isSquare_kappa_false, isSquare_kappa_true hφ]; tauto

/-- The new coin of a test: it keeps the opened value when the form `φ` becomes `φ'` and the bit becomes `newBit`. -/
def newCoin (φ φ' : Fq) (b : Bool) : Fqˣ := rt (φ * kappa b) * (rt (φ' * kappa (newBit φ φ' b)))⁻¹

theorem test_keep {φ φ' : Fq} (hφ : φ ≠ 0) (hφ' : φ' ≠ 0) (b : Bool) (τ : Fq) :
    φ' * kappa (newBit φ φ' b) * (τ * (newCoin φ φ' b : Fq)) ^ 2 = φ * kappa b * τ ^ 2 := by
  have h1 := rt_spec (mul_ne_zero hφ (kappa_ne_zero b))
  have h2 := rt_spec (mul_ne_zero hφ' (kappa_ne_zero (newBit φ φ' b)))
  rw [cls_newBit hφ hφ'] at h2
  have hY := (rt (φ' * kappa (newBit φ φ' b))).ne_zero
  rw [newCoin, Units.val_mul, Units.val_inv_eq_inv_val]
  generalize (rt (φ * kappa b) : Fq) = X at h1 ⊢
  generalize (rt (φ' * kappa (newBit φ φ' b)) : Fq) = Y at h2 hY ⊢
  generalize cls (φ * kappa b) = C at h1 h2
  rw [h2]
  conv_rhs => rw [h1]
  field_simp

theorem newCoin_newCoin (φ φ' : Fq) (b : Bool) : newCoin φ φ' b * newCoin φ' φ (newBit φ φ' b) = 1 := by
  rw [newCoin, newCoin, newBit_newBit]
  group

end GyreHelped.Ahead
