import NistP.Cert.Shell.Ideal
import NistP.Cert.Shell.Basic
import NistP.Protocol.Compare
import NistP.Formulas.Repr
/-!
# The field identities behind the functions on points and scalars, for both curves
-/
namespace NistP.Shell
open Curve
variable {C : Curve}

theorem loadPoint_spec {bs : Bytes} (hl : bs.length = 2 * C.bytes) :
    ((Shell.loadPoint C bs).2 = true ↔ (beNat (bs.take C.bytes) < C.p ∧ beNat (bs.drop C.bytes) < C.p) ∧
      rhs ((beNat (bs.take C.bytes) : ℕ) : C.F) - ((beNat (bs.drop C.bytes) : ℕ) : C.F) ^ 2 = 0) ∧
    ((Shell.loadPoint C bs).2 = true →
      IsAff (Shell.loadPoint C bs).1 ((beNat (bs.take C.bytes) : ℕ) : C.F) ((beNat (bs.drop C.bytes) : ℕ) : C.F)) ∧
    (¬ (Shell.loadPoint C bs).2 = true → (Shell.loadPoint C bs).1 = C.G) := by
  cases h : C.decodeXY bs with
  | none =>
    simp only [Shell.loadPoint, h, Option.isSome_none, Option.getD_none, Bool.false_eq_true, false_iff, false_imp_iff,
      not_false_eq_true, true_imp_iff, and_true]
    rintro ⟨⟨hx, hy⟩, e⟩
    obtain ⟨P, hP⟩ := exists_isAff_of_eqn (C := C) (x := beNat (bs.take C.bytes)) (y := beNat (bs.drop C.bytes))
      (by rw [rhs] at e; linear_combination -e)
    have : C.decodeXY bs = some P := decodeXY_eq_some_iff.2 ⟨hP.ne_zero, by
      rw [encodeXY_of_isAff hP, ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy, beBytes_beNat' (by simp; omega),
        beBytes_beNat' (by simp; omega), List.take_append_drop]⟩
    rw [h] at this; cases this
  | some P =>
    obtain ⟨h0, rfl⟩ := decodeXY_eq_some_iff.1 h
    obtain ⟨x, y, hP⟩ := exists_isAff h0
    have e1 : (C.encodeXY P).take C.bytes = beBytes C.bytes x.val := by
      rw [encodeXY_of_isAff hP, List.take_left' (by simp)]
    have e2 : (C.encodeXY P).drop C.bytes = beBytes C.bytes y.val := by
      rw [encodeXY_of_isAff hP, List.drop_left' (by simp)]
    simp only [Shell.loadPoint, h, Option.isSome_some, Option.getD_some, e1, e2, beNat_beBytes (val_lt_bytes _),
      ZMod.natCast_zmod_val, true_iff, true_imp_iff, not_true_eq_false, false_imp_iff, and_true]
    exact ⟨⟨⟨ZMod.val_lt x, ZMod.val_lt y⟩, by rw [rhs, hP.eqn]; ring⟩, hP⟩

theorem jac_add_spec {s : C.S} {hs : s ≠ 0} {P Q : C.Point} {X1 Y1 Z1 X2 Y2 Z2 u1 u2 s1 s2 z h r X3 Y3 Z3 : C.F}
    (hP : Rep.jac P X1 Y1 Z1) (hQ : Rep.jac Q X2 Y2 Z2)
    (e1 : u1 = X1 * Z2 ^ 2) (e2 : u2 = X2 * Z1 ^ 2) (e3 : s1 = Y1 * Z2 ^ 3) (e4 : s2 = Y2 * Z1 ^ 3) (e5 : z = Z1 * Z2)
    (eh : Sel (u2 - u1 = 0) h (2 * s1) (u2 - u1)) (er : Sel (u2 - u1 = 0) r (3 * ((u1 - z ^ 2) * (u1 + z ^ 2))) (s2 - s1))
    (eZ : Z3 = z * h) (eX : X3 = r ^ 2 - (u1 + u2) * h ^ 2) (eY : Y3 = r * (u1 * h ^ 2 - X3) - s1 * h ^ 3) :
    Rep.jac ((ideal C s hs).add P Q).1 X3 Y3 Z3 ∧
      (((ideal C s hs).add P Q).2 = true ↔ u2 - u1 = 0 ∧ ¬ s2 - s1 = 0) := by
  obtain ⟨x1, y1, a1, z1, rfl, rfl⟩ := hP
  obtain ⟨x2, y2, a2, z2, rfl, rfl⟩ := hQ
  have hz : z ≠ 0 := e5 ▸ mul_ne_zero z1 z2
  have f1 : u1 = x1 * z ^ 2 := by rw [e1, e5]; ring
  have f2 : u2 = x2 * z ^ 2 := by rw [e2, e5]; ring
  have f3 : s1 = y1 * z ^ 3 := by rw [e3, e5]; ring
  have f4 : s2 = y2 * z ^ 3 := by rw [e4, e5]; ring
  have hx : u2 - u1 = 0 ↔ x1 = x2 := by
    rw [f1, f2, ← sub_mul, mul_eq_zero, sub_eq_zero, eq_comm]; simp [hz]
  have hy : s2 - s1 = 0 ↔ y1 = y2 := by
    rw [f3, f4, ← sub_mul, mul_eq_zero, sub_eq_zero, eq_comm]; simp [hz]
  have y0 : 2 * y1 ≠ 0 := mul_ne_zero C.two_ne_zero_F (y_ne_zero a1)
  clear e1 e2 e3 e4 e5
  by_cases c : x1 = x2
  · have eh := eh.1 (hx.2 c); have er := er.1 (hx.2 c)
    subst c
    have h0 : h ≠ 0 := by rw [eh, f3, ← mul_assoc]; exact mul_ne_zero y0 (pow_ne_zero _ hz)
    obtain ⟨l, hl⟩ : ∃ l, l * (2 * y1) = 3 * x1 ^ 2 + (-3) := ⟨_, div_mul_cancel₀ _ y0⟩
    have hr : r = l * (z * h) := by rw [er, eh, f1, f3]; linear_combination -z ^ 4 * hl
    have d : Rep.jac (P + P) X3 Y3 Z3 := by
      refine ⟨_, _, a1.double y0 hl, eZ ▸ mul_ne_zero hz h0, ?_, ?_⟩
      · rw [eX, eZ, hr, f1, f2]; ring
      · rw [eY, eX, eZ, hr, f1, f2, f3]; ring
    by_cases c2 : y1 = y2
    · subst c2
      obtain rfl := a1.point_eq a2
      have n0 : P + P ≠ 0 := fun e => y0 (a1.add_self_eq_zero_iff.1 e)
      simpa [ideal, n0, hy] using d
    · have : P + Q = 0 := by
        rcases (a1.x_eq_iff a2).1 rfl with e | e
        · exact absurd (a1.unique (e ▸ a2)).2 c2
        · rw [e, neg_add_cancel]
      simpa [ideal, this, hx, hy, c2] using d
  · have eh := eh.2 (mt hx.1 c); have er := er.2 (mt hx.1 c)
    have h0 : h ≠ 0 := eh ▸ mt hx.1 c
    have c' : x1 - x2 ≠ 0 := sub_ne_zero.2 c
    obtain ⟨l, hl⟩ : ∃ l, l * (x1 - x2) = y1 - y2 := ⟨_, div_mul_cancel₀ _ c'⟩
    have hr : r = l * (z * h) := by rw [er, eh, f1, f2, f3, f4]; linear_combination z ^ 3 * hl
    have a3 := a1.add a2 c hl
    have d : Rep.jac (P + Q) X3 Y3 Z3 := by
      refine ⟨_, _, a3, eZ ▸ mul_ne_zero hz h0, ?_, ?_⟩
      · rw [eX, eZ, hr, f1, f2]; ring
      · rw [eY, eX, eZ, hr, f1, f2, f3]; ring
    simpa [ideal, a3.ne_zero, hx, c] using d

theorem val_of_cast {n : ℕ} {x : C.F} (h : n < C.p) (e : (n : C.F) = x) : n = x.val := by
  rw [← e, ZMod.val_cast_of_lt h]

theorem val_of_cast_S {n : ℕ} {x : C.S} (h : n < C.n) (e : (n : C.S) = x) : n = x.val := by
  rw [← e, ZMod.val_cast_of_lt h]

theorem cast_S_eq_zero {n : ℕ} (h : n < C.n) : (n : C.S) = 0 ↔ n = 0 := by
  have := natCast_S_ne_zero_iff (C := C) h
  constructor
  · intro e; by_contra c; exact this.2 (Nat.pos_of_ne_zero c) e
  · rintro rfl; simp

theorem encode_eq {P : C.Point} {a b : C.F} {x y : ℕ} (h : IsAff P a b) (hx : x < C.p) (hy : y < C.p)
    (ex : (x : C.F) = a) (ey : (y : C.F) = b) : beBytes C.bytes x ++ beBytes C.bytes y = C.encodeXY P := by
  rw [encodeXY_of_isAff h, ← val_of_cast hx ex, ← val_of_cast hy ey]

/-- Decompression: `w` is the candidate root, `y` is `w` or `-w` by the parity that the tag asks for. -/
theorem lift_spec {t : UInt8} {bs : Bytes} (hl : bs.length = C.bytes) {e w : C.F} {x y y₀ y₁ : ℕ}
    (he : beNat bs < C.p → e = (beNat bs : ℕ)) (hw : w = rhs e ^ ((C.p + 1) / 4))
    (hx : x < C.p) (ex : (x : C.F) = e) (h0 : y₀ < C.p) (e0 : (y₀ : C.F) = w) (h1 : y₁ < C.p) (e1 : (y₁ : C.F) = -w)
    (hy : Sel (y₀ % 2 ≠ t.toNat % 2) y y₁ y₀) :
    ((C.decodeC (t :: bs)).isSome = true ↔
      ((t.toNat = 2 ∨ t.toNat = 3) ∧ beNat bs < C.p) ∧ rhs e - w ^ 2 = 0) ∧
    ∀ P, C.decodeC (t :: bs) = some P → beBytes C.bytes x ++ beBytes C.bytes y = C.encodeXY P := by
  have key : (t.toNat = 2 ∨ t.toNat = 3) → beNat bs < C.p → rhs e - w ^ 2 = 0 →
      ∃ P, C.decodeC (t :: bs) = some P ∧ beBytes C.bytes x ++ beBytes C.bytes y = C.encodeXY P := by
    intro ht hb hr
    obtain ⟨P, hP⟩ := exists_isAff_of_eqn (C := C) (x := e) (y := w) (by rw [rhs] at hr; linear_combination -hr)
    have par := val_neg_parity (y_ne_zero hP)
    rw [← val_of_cast h0 e0, ← val_of_cast h1 e1] at par
    have fin : ∀ (Q : C.Point) (v : C.F), IsAff Q e v → y < C.p → (y : C.F) = v → y % 2 = t.toNat % 2 →
        ∃ P, C.decodeC (t :: bs) = some P ∧ beBytes C.bytes x ++ beBytes C.bytes y = C.encodeXY P := by
      intro Q v hQ hy ey hp
      refine ⟨Q, decodeC_eq_some_iff.2 ⟨hQ.ne_zero, ?_⟩, encode_eq hQ hx hy ex ey⟩
      rw [encodeC_of_isAff hQ, he hb, ZMod.val_cast_of_lt hb, beBytes_beNat' hl, ← val_of_cast hy ey]
      congr 1
      apply UInt8.toNat_inj.1
      split <;> simp <;> omega
    by_cases c : y₀ % 2 ≠ t.toNat % 2
    · have := hy.1 c; subst this
      exact fin _ _ hP.neg h1 e1 (by omega)
    · have := hy.2 c; subst this
      exact fin _ _ hP h0 e0 (by omega)
  have back : ∀ P, C.decodeC (t :: bs) = some P →
      ((t.toNat = 2 ∨ t.toNat = 3) ∧ beNat bs < C.p) ∧ rhs e - w ^ 2 = 0 := by
    intro P h
    obtain ⟨n0, h⟩ := decodeC_eq_some_iff.1 h
    obtain ⟨a, b, hP⟩ := exists_isAff n0
    rw [encodeC_of_isAff hP] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    have hb : beNat (beBytes C.bytes a.val) = a.val := beNat_beBytes (val_lt_bytes _)
    rw [hb] at he ⊢
    have := he (ZMod.val_lt a)
    rw [ZMod.natCast_zmod_val] at this
    subst this
    refine ⟨⟨by split <;> simp, ZMod.val_lt _⟩, ?_⟩
    rw [hw, sub_eq_zero, eq_comm]
    exact (sqrtCand_sq_eq_iff _).2 ((exists_point_iff _).1 ⟨P, b, hP⟩)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun P h => ?_⟩
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
    exact back P hP
  · obtain ⟨P, hP, -⟩ := key h.1.1 h.1.2 h.2
    rw [hP]; rfl
  · have b := back P h
    obtain ⟨Q, hQ, e⟩ := key b.1.1 b.1.2 b.2
    rw [h] at hQ; cases hQ; exact e

end NistP.Shell
