import NistP.Spec.Exec
import NistP.Spec.Short
import Mathlib.FieldTheory.Finite.Basic

/-!
# Soundness of the checks without inversion

The checks of `NistP.Spec.Exec` compute modulo `m`; their conclusions hold in any field `F` in which
`m` is zero.
-/
namespace NistP

theorem shiftRight_step (k i : ℕ) : k >>> i = 2 * (k >>> (i + 1)) + k >>> i % 2 := by
  rw [Nat.shiftRight_succ]; omega

theorem shiftRight_log2 {k : ℕ} (h : k ≠ 0) : k >>> k.log2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := Nat.log2_self_le h
  have h2 := Nat.lt_log2_self (n := k)
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at h2; omega)

theorem shiftRight_log2_succ (k : ℕ) : k >>> (k.log2 + 1) = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt Nat.lt_log2_self

theorem beq_mod_two (x : ℕ) :
    (Nat.beq (x % 2) 1 = true ∧ x % 2 = 1) ∨ (Nat.beq (x % 2) 1 = false ∧ x % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem powModAux_eq (m a e : ℕ) : ∀ i, powModAux m a e i (a ^ (e >>> i) % m) = a ^ e % m
  | 0 => rfl
  | i + 1 => by
    rw [powModAux, seq_eq, ← powModAux_eq m a e i]
    congr 1
    rcases beq_mod_two (e >>> i) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, Bool.cond_true, shiftRight_step e i, h', pow_succ, two_mul, pow_add]
      simp [Nat.mul_mod]
    · rw [h, Bool.cond_false, shiftRight_step e i, h', add_zero, two_mul, pow_add]
      simp [Nat.mul_mod]

/-- STATUS: `powMod a e m` is `a ^ e` modulo `m`. -/
theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  rw [← powModAux_eq m a e (e.log2 + 1), shiftRight_log2_succ, pow_zero, powMod]

/-- STATUS: `invMod a p` is the inverse of `a` modulo an odd prime `p` (and zero for zero). -/
theorem invMod_cast {p : ℕ} [hp : Fact p.Prime] (h2 : 2 < p) (a : ℕ) :
    ((invMod a p : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  rw [invMod, powMod_eq, ZMod.natCast_mod, Nat.cast_pow]
  by_cases h : (a : ZMod p) = 0
  · rw [h, zero_pow (by omega), inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h

theorem invMod_lt (a : ℕ) {m : ℕ} (h : 0 < m) : invMod a m < m := by
  rw [invMod, powMod_eq]; exact Nat.mod_lt _ h

variable {F : Type*} [Field F] {a b : F} {m : ℕ}

theorem cast_mod_of_zero (hm : (m : F) = 0) (x : ℕ) : ((x % m : ℕ) : F) = x := by
  conv_rhs => rw [← Nat.mod_add_div x m]
  push_cast; rw [hm]; ring

theorem cast_pred_of_zero (hm : (m : F) = 0) (h0 : 0 < m) : ((m - 1 : ℕ) : F) = -1 := by
  rw [Nat.cast_sub h0, hm]; simp

theorem cast_ne_zero_of_gcd (hm : (m : F) = 0) {z : ℕ} (h : Nat.gcd z m = 1) : (z : F) ≠ 0 := by
  intro hz
  have := congrArg (Int.cast : ℤ → F) (Nat.gcd_eq_gcd_ab z m)
  push_cast at this
  rw [h, hz, hm] at this
  simp at this

/-- If `Z` is not zero then `(X, Y, Z)` are Jacobian coordinates of `P`. -/
def JacRep (P : Pt a b) (X Y Z : ℕ) : Prop :=
  (Z : F) ≠ 0 → IsAff P ((X : F) / (Z : F) ^ 2) ((Y : F) / (Z : F) ^ 3)

variable [DecidableEq F]

theorem Jac.dbl_sound (hm : (m : F) = 0) {c a' X Y Z : ℕ} (hc : (c : F) = -1) (ha : (a' : F) = a)
    {P : Pt a b} (h : JacRep P X Y Z) :
    ∃ X' Y' Z', JacRep (P + P) X' Y' Z' ∧
      ∀ k : ℕ → ℕ → ℕ → Jac, Jac.dbl m c a' X Y Z k = k X' Y' Z' := by
  refine ⟨_, _, _, ?_, fun k => by simp only [Jac.dbl, seq_eq]; rfl⟩
  intro hZ
  simp only [cast_mod_of_zero hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hc, ha] at hZ ⊢
  have hZ0 : (Z : F) ≠ 0 := fun e => hZ (by rw [e, mul_zero])
  have hY0 : (Y : F) ≠ 0 := fun e => hZ (by rw [e, mul_zero, zero_mul])
  have h2 : (2 : F) ≠ 0 := fun e => hZ (by rw [e, zero_mul, zero_mul])
  have := (h hZ0).double (l := (3 * (X : F) * X + a * (Z : F) ^ 4) / (2 * Y * Z))
    (by positivity) (by field_simp)
  convert this using 1 <;> field_simp <;> ring

theorem Jac.addAff_sound (hm : (m : F) = 0) {c x y X Y Z : ℕ} (hc : (c : F) = -1)
    {P Q : Pt a b} (h : JacRep P X Y Z) (hQ : IsAff Q (x : F) (y : F)) :
    ∃ X' Y' Z', JacRep (P + Q) X' Y' Z' ∧
      ∀ k : ℕ → ℕ → ℕ → Jac, Jac.addAff m c x y X Y Z k = k X' Y' Z' := by
  refine ⟨_, _, _, ?_, fun k => by simp only [Jac.addAff, seq_eq]; rfl⟩
  intro hZ
  simp only [cast_mod_of_zero hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hc] at hZ ⊢
  have hZ0 : (Z : F) ≠ 0 := left_ne_zero_of_mul hZ
  have hH := right_ne_zero_of_mul hZ
  generalize hHd : (x : F) * (Z * Z) + -1 * X = H at hH hZ ⊢
  have hX : (X : F) = x * Z ^ 2 - H := by rw [← hHd]; ring
  have := (h hZ0).add hQ (l := ((y : F) * (Z * Z) * Z + -1 * Y) / (Z * H))
    (fun e => hH (by rw [← hHd, ← e]; field_simp; ring)) (by rw [hX]; field_simp; ring)
  convert this using 1 <;> rw [hX] <;> field_simp <;> ring

theorem Jac.mulAux_sound (hm : (m : F) = 0) {c a' x y k : ℕ} (hc : (c : F) = -1)
    (ha : (a' : F) = a) {P : Pt a b} (hP : IsAff P (x : F) (y : F)) :
    ∀ (i X Y Z : ℕ), JacRep ((k >>> i) • P) X Y Z →
      JacRep (k • P) (Jac.mulAux m c a' x y k i X Y Z).X (Jac.mulAux m c a' x y k i X Y Z).Y
        (Jac.mulAux m c a' x y k i X Y Z).Z
  | 0, _, _, _, h => h
  | i + 1, X, Y, Z, h => by
    obtain ⟨X', Y', Z', h', e⟩ := Jac.dbl_sound hm hc ha h
    rw [Jac.mulAux, e]
    rcases beq_mod_two (k >>> i) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · obtain ⟨X'', Y'', Z'', h'', e'⟩ := Jac.addAff_sound hm hc h' hP
      rw [hb, Bool.cond_true, e']
      refine Jac.mulAux_sound hm hc ha hP i _ _ _ ?_
      rwa [shiftRight_step k i, hb', two_mul, add_nsmul, add_nsmul, one_nsmul]
    · rw [hb, Bool.cond_false]
      refine Jac.mulAux_sound hm hc ha hP i _ _ _ ?_
      rwa [shiftRight_step k i, hb', two_mul, add_zero, add_nsmul]

theorem Jac.mul_sound (hm : (m : F) = 0) (h0 : 0 < m) {a' x y k : ℕ} (hk : 0 < k)
    (ha : (a' : F) = a) {P : Pt a b} (hP : IsAff P (x : F) (y : F)) :
    JacRep (k • P) (Jac.mul m a' k x y).X (Jac.mul m a' k x y).Y (Jac.mul m a' k x y).Z := by
  rw [Jac.mul, seq_eq]
  refine Jac.mulAux_sound hm (cast_pred_of_zero hm h0) ha hP _ _ _ _ fun _ => ?_
  simpa [shiftRight_log2 hk.ne'] using hP

/-- STATUS: If `isMul m a k x y x' y'` accepts, then `k (x, y) = (x', y')` on the curve with
coefficient `a` through `(x, y)`, over any field in which `m` is zero. -/
theorem isMul_sound (hm : (m : F) = 0) {a' k x y x' y' : ℕ} (ha : (a' : F) = a) {P : Pt a b}
    (hP : IsAff P (x : F) (y : F)) (h : isMul m a' k x y x' y' = true) :
    IsAff (k • P) (x' : F) (y' : F) := by
  simp only [isMul, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hk, h0⟩, hg⟩, hx⟩, hy⟩ := h
  have hZ := cast_ne_zero_of_gcd hm hg
  have := Jac.mul_sound hm h0 hk ha hP hZ
  have hx := congrArg (Nat.cast : ℕ → F) hx
  have hy := congrArg (Nat.cast : ℕ → F) hy
  simp only [cast_mod_of_zero hm, Nat.cast_mul] at hx hy
  rw [← hx, ← hy] at this
  convert this using 1 <;> field_simp

theorem isMulFinite_sound (hm : (m : F) = 0) {a' k x y : ℕ} (ha : (a' : F) = a) {P : Pt a b}
    (hP : IsAff P (x : F) (y : F)) (h : isMulFinite m a' k x y = true) : k • P ≠ 0 := by
  simp only [isMulFinite, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hk, h0⟩, hg⟩ := h
  exact (Jac.mul_sound hm h0 hk ha hP (cast_ne_zero_of_gcd hm hg)).ne_zero

theorem isAdd_sound {p : ℕ} [CharP F p] {c x₁ y₁ x₂ y₂ x₃ y₃ : ℕ} (hc : (c : F) = -1)
    {P Q : Pt a b} (hP : IsAff P (x₁ : F) (y₁ : F)) (hQ : IsAff Q (x₂ : F) (y₂ : F))
    (h0 : 0 < p) (h : isAdd p c x₁ y₁ x₂ y₂ x₃ y₃ = true) : IsAff (P + Q) (x₃ : F) (y₃ : F) := by
  have hm : (p : F) = 0 := CharP.cast_eq_zero F p
  simp only [isAdd, seq_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hd, hx⟩, hy⟩ := h
  have hd : (((x₁ + c * x₂) % p : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro e
    rw [Nat.eq_zero_of_dvd_of_lt e (Nat.mod_lt _ h0)] at hd
    simp at hd
  have hx := congrArg (Nat.cast : ℕ → F) hx
  have hy := congrArg (Nat.cast : ℕ → F) hy
  simp only [cast_mod_of_zero hm, Nat.cast_mul, Nat.cast_add, hc] at hx hy hd
  have hd' : (x₁ : F) - x₂ ≠ 0 := fun e => hd (by linear_combination e)
  have := hP.add hQ (l := ((y₁ : F) - y₂) / (x₁ - x₂)) (sub_ne_zero.1 hd') (by field_simp)
  have ex : (((y₁ : F) - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = x₃ := by
    field_simp; linear_combination -hx
  rw [ex] at this
  convert this using 1
  field_simp; linear_combination hy

end NistP
