import NistP.Spec.Module
import NistP.Spec.ExecJac
import NistP.Spec.Count

/-!
# The computable group law is the group law

`Curve.toExec` sends a point to its reduced coordinates. It is injective, its range is
given by `Params.onCurve`, and it carries the group operations to those of `NistP.Spec.Exec`.
-/
namespace NistP.Curve
variable (C : Curve)

/-- The reduced coordinates of a point. -/
def toExec : C.Point → EPoint
  | .zero => none
  | .some x y _ => some (x.val, y.val)

theorem three_lt_p : 3 < C.p := by
  have h := C.p_lower
  have : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)
  omega

theorem three_lt_n : 3 < C.n := by
  have h := C.n_lower
  have : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)
  omega

theorem two_ne_zero' : (2 : C.F) ≠ 0 := fun e => by
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 C.p).1 (by exact_mod_cast e))
  have := C.three_lt_p
  omega

theorem cast_p_sub {x : ℕ} (h : x ≤ C.p) : ((C.p - x : ℕ) : C.F) = -(x : C.F) := by
  rw [Nat.cast_sub h, ZMod.natCast_self, zero_sub]

theorem cast_p_sub_three : ((C.p - 3 : ℕ) : C.F) = -3 := by
  rw [C.cast_p_sub C.three_lt_p.le]; rfl

theorem cast_p_sub_one : ((C.p - 1 : ℕ) : C.F) = -1 := by
  rw [C.cast_p_sub C.p_prime.one_le, Nat.cast_one]

variable {C}

theorem cast_p_sub_val (x : C.F) : ((C.p - x.val : ℕ) : C.F) = -x := by
  rw [C.cast_p_sub (ZMod.val_lt x).le, ZMod.natCast_zmod_val]

@[simp] theorem toExec_zero : C.toExec 0 = none := rfl

theorem toExec_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    C.toExec P = some (x.val, y.val) := by
  obtain ⟨h, rfl⟩ := h; rfl

theorem toExec_eq_none_iff {P : C.Point} : C.toExec P = none ↔ P = 0 := by
  cases P with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some x y h => exact ⟨nofun, fun e => absurd e (IsAff.ne_zero ⟨h, rfl⟩)⟩

theorem toExec_eq_some_iff {P : C.Point} {x y : ℕ} :
    C.toExec P = some (x, y) ↔ x < C.p ∧ y < C.p ∧ IsAff P (x : C.F) (y : C.F) := by
  constructor
  · intro h
    have h0 : P ≠ 0 := fun e => by rw [e] at h; cases h
    obtain ⟨x', y', h'⟩ := exists_isAff h0
    rw [toExec_of_isAff h'] at h
    cases h
    exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simpa using h'⟩
  · rintro ⟨hx, hy, h⟩
    rw [toExec_of_isAff h, ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy]

theorem toExec_injective : Function.Injective C.toExec := by
  intro P Q h
  rcases e : C.toExec Q with _ | ⟨x, y⟩
  · rw [toExec_eq_none_iff.1 e, toExec_eq_none_iff.1 (h.trans e)]
  · exact (toExec_eq_some_iff.1 (h.trans e)).2.2.point_eq (toExec_eq_some_iff.1 e).2.2

theorem toExec_G : C.toExec C.G = C.g := toExec_eq_some_iff.2 ⟨C.gx_lt, C.gy_lt, C.G_isAff⟩

/-- A pair of field elements that satisfies the equation is a point. -/
theorem exists_isAff_of_eqn {x y : C.F} (h : y ^ 2 = x ^ 3 + (-3) * x + C.b) :
    ∃ P : C.Point, IsAff P x y := exists_isAff_of_disc C.two_ne_zero' C.disc_ne h

/-- STATUS: The test `onCurve x y` accepts exactly the reduced coordinates of finite points. -/
theorem onCurve_iff {x y : ℕ} :
    C.onCurve x y = true ↔ ∃ P : C.Point, C.toExec P = some (x, y) := by
  simp only [Params.onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, toExec_eq_some_iff,
    ← ZMod.natCast_eq_natCast_iff']
  push_cast
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    obtain ⟨P, hP⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := y) (by linear_combination h)
    exact ⟨P, hx, hy, hP⟩
  · rintro ⟨P, hx, hy, hP⟩
    exact ⟨⟨hx, hy⟩, by linear_combination hP.eqn⟩

theorem invMod_cast (a : ℕ) : ((invMod a C.p : ℕ) : C.F) = (a : C.F)⁻¹ := NistP.invMod_cast (by have := C.three_lt_p; omega) a

theorem invMod_cast_n (a : ℕ) : ((invMod a C.n : ℕ) : C.S) = (a : C.S)⁻¹ := NistP.invMod_cast (by have := C.three_lt_n; omega) a

/-- STATUS: The computable negation is the negation of the group. -/
theorem toExec_neg (P : C.Point) : C.neg (C.toExec P) = C.toExec (-P) := by
  by_cases h0 : P = 0
  · subst h0; rfl
  · obtain ⟨x, y, h⟩ := exists_isAff h0
    rw [toExec_of_isAff h, toExec_of_isAff h.neg, Params.neg, ← ZMod.val_natCast, cast_p_sub_val]

theorem ofSlope_eq (l : ℕ) (x₁ y₁ x₂ : C.F) :
    C.ofSlope l x₁.val y₁.val x₂.val = some (((l : C.F) ^ 2 - x₁ - x₂).val,
      ((l : C.F) * (x₁ - ((l : C.F) ^ 2 - x₁ - x₂)) - y₁).val) := by
  have e : (l * l + (C.p - x₁.val) + (C.p - x₂.val)) % C.p = ((l : C.F) ^ 2 - x₁ - x₂).val := by
    rw [← ZMod.val_natCast]; congr 1
    rw [Nat.cast_add, Nat.cast_add, cast_p_sub_val, cast_p_sub_val]; push_cast; ring
  simp only [Params.ofSlope, seq_eq, e]
  rw [← ZMod.val_natCast]; congr 3
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, cast_p_sub_val, cast_p_sub_val,
    ZMod.natCast_zmod_val]; ring

/-- STATUS: The computable addition is the addition of the group, for all pairs of points. -/
theorem toExec_add (P Q : C.Point) : C.add (C.toExec P) (C.toExec Q) = C.toExec (P + Q) := by
  by_cases hP : P = 0
  · subst hP; rw [zero_add]; rfl
  obtain ⟨x₁, y₁, h₁⟩ := exists_isAff hP
  by_cases hQ : Q = 0
  · subst hQ; rw [add_zero, toExec_of_isAff h₁]; rfl
  obtain ⟨x₂, y₂, h₂⟩ := exists_isAff hQ
  rw [toExec_of_isAff h₁, toExec_of_isAff h₂, Params.add]
  have hy : (y₁.val + y₂.val) % C.p = 0 ↔ y₁ + y₂ = 0 := by
    rw [← ZMod.val_add, ZMod.val_eq_zero]
  split_ifs with hx hy'
  · obtain rfl : x₁ = x₂ := ZMod.val_injective _ hx
    have h' := h₂.neg
    rw [show -y₂ = y₁ by linear_combination -(hy.1 hy')] at h'
    rw [h₁.point_eq h', neg_add_cancel]; rfl
  · obtain rfl : x₁ = x₂ := ZMod.val_injective _ hx
    have hne : y₁ + y₂ ≠ 0 := fun e => hy' (hy.2 e)
    obtain rfl : P = Q := ((h₁.x_eq_iff h₂).1 rfl).resolve_right fun e =>
      hne (by have := ((e ▸ h₁).unique h₂.neg).2; linear_combination this)
    obtain rfl := (h₁.unique h₂).2
    have h2 : 2 * y₁ ≠ 0 := by rwa [two_mul]
    rw [seq_eq, ofSlope_eq]
    set l := (((3 * x₁.val * x₁.val + (C.p - 3)) * invMod (2 * y₁.val) C.p % C.p : ℕ) : C.F) with hl
    have := h₁.double (l := l) h2 (by
      rw [hl, ZMod.natCast_mod, Nat.cast_mul, invMod_cast, Nat.cast_add, C.cast_p_sub_three]
      push_cast [ZMod.natCast_zmod_val]
      rw [mul_assoc, inv_mul_cancel₀ h2]; ring)
    rw [toExec_of_isAff this, show l ^ 2 - x₁ - x₁ = l ^ 2 - 2 * x₁ by ring]
  · have hx' : x₁ ≠ x₂ := fun e => hx (by rw [e])
    rw [seq_eq, ofSlope_eq]
    refine (toExec_of_isAff (h₁.add h₂ hx' ?_)).symm
    rw [ZMod.natCast_mod, Nat.cast_mul, invMod_cast, Nat.cast_add, Nat.cast_add, cast_p_sub_val,
      cast_p_sub_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← sub_eq_add_neg,
      ← sub_eq_add_neg, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hx'), mul_one]

theorem toExec_mulAux (k : ℕ) (P : C.Point) :
    ∀ i, C.mulAux k (C.toExec P) i (C.toExec ((k >>> i) • P)) = C.toExec (k • P)
  | 0 => rfl
  | i + 1 => by
    rw [Params.mulAux, ← toExec_mulAux k P i, toExec_add, toExec_add]
    rcases beq_mod_two (k >>> i) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, Bool.cond_true, shiftRight_step k i, h', two_mul, add_nsmul, add_nsmul, one_nsmul]
    · rw [h, Bool.cond_false, shiftRight_step k i, h', two_mul, add_zero, add_nsmul]

/-- STATUS: The computable double-and-add multiplies any point by any number. -/
theorem toExec_mul (k : ℕ) (P : C.Point) : C.mul k (C.toExec P) = C.toExec (k • P) := by
  rw [← toExec_mulAux k P (k.log2 + 1), shiftRight_log2_succ, zero_nsmul]; rfl

/-- STATUS: If `isMul k (x, y) (x', y')` accepts and `P` is the point `(x, y)`, then `k P` is the
point `(x', y')`. -/
theorem isMul_sound {k : ℕ} {A B : ℕ × ℕ} {P : C.Point} (hP : IsAff P (A.1 : C.F) (A.2 : C.F))
    (h : C.isMul k A B = true) : IsAff (k • P) (B.1 : C.F) (B.2 : C.F) := 
  NistP.isMul_sound (ZMod.natCast_self _) C.cast_p_sub_three hP h

end NistP.Curve
