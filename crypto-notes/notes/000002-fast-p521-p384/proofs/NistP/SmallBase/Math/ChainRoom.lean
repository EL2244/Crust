import NistP.SmallBase.Math.Chains
import NistP.Formulas.RunTactic
import NistP.Formulas.Frame
/-! # Rooms of chains -/
namespace NistP.SmallBase
variable {K : Type} [Field K] {r : List K} {n : ℕ}

/-- The elements at these places -/
def read (r : List K) (l : List ℕ) : List K := l.map (r.getD · 0)

theorem room {P : (ℕ → K) → List K → Prop} {l} (h : ∀ g, P g ((ringOps K).play l ((List.range n).map g))) (hr : r.length = n) : P (r.getD · 0) ((ringOps K).play l r) := by
  have := h (r.getD · 0)
  rwa [show (List.range n).map (r.getD · 0) = r from List.ext_getElem (by simp [hr]) fun i _ c => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]] at this

/-- What a part leaves, without the part -/
theorem played {l} (P : (ℕ → K) → List K → Prop) (Q : List K → Prop) (h : P (r.getD · 0) ((ringOps K).play l r)) (k : ∀ o, P (r.getD · 0) o → Q o) : Q ((ringOps K).play l r) := k _ h

theorem many_eq (a : K) : ∀ k, (ringOps K).many a k = k * a
  | 0 => by simp [Ops.many, ringOps]
  | k + 1 => by rw [Ops.many, many_eq a k]; simp [ringOps, add_mul]

theorem stored_eq (h : Chain) (t : K × K) : (ringOps K).stored h t = (h.fx * t.1, h.fn * t.2) := by
  have e (k : ℤ) (a : K) : (ringOps K).by' k a = k * a := by
    rw [Ops.by', many_eq]; split
    · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega)]; simp [ringOps]
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  simp [Ops.stored, e]

theorem give_length (t : K × K) : (Ops.give r t).length = r.length := by simp [Ops.give]
theorem give_getD (hr : 8 ≤ r.length) (t : K × K) (i) : (Ops.give r t).getD i 0 = if i = 7 then t.2 else if i = 6 then t.1 else r.getD i 0 := by
  simp only [Ops.give, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set, eq_comm (a := i)]
  split_ifs <;> first | omega | rfl

theorem goes {G : Type} [AddCommGroup G] {R : G} (h : ∀ i, (2 : ℤ) ^ i • R ≠ 0) (j k : ℕ) : (2 : ℤ) ^ j • (-2 : ℤ) ^ k • R ≠ 0 := by
  rw [smul_smul, neg_pow, mul_left_comm, ← pow_add, mul_smul]
  rcases neg_one_pow_eq_or ℤ k with e | e <;> simpa [e] using h (j + k)

variable [DecidableEq K] {b F c : K} {P Q : Pt (-3 : K) b}

/-- The results of leave -/
def Ends (F : K) (P : Pt (-3 : K) b) (o : List K) : Prop := ∃ Z, Z ≠ 0 ∧ (o.getD 14 0, o.getD 15 0) = (Z ^ 2, Z ^ 3) ∧ Over (F * Z) P (o.getD 12 0, o.getD 13 0)
theorem opening_getD (h : Chain) (e : 11 ≤ h.room) (t u : K × K) (f : K) : let r := (((Ops.give (.replicate h.room (ringOps K).zero) ((ringOps K).stored h t)).set 8 u.1).set 9 u.2).set 10 f
    r.getD 6 0 = h.fx * t.1 ∧ r.getD 7 0 = h.fn * t.2 ∧ r.getD 8 0 = u.1 ∧ r.getD 9 0 = u.2 ∧ r.getD 10 0 = f := by
  simp [Ops.give, stored_eq, List.getD_eq_getElem?_getD, List.getElem?_set, show 6 < h.room by omega, show 7 < h.room by omega, show 8 < h.room by omega, show 9 < h.room by omega, show 10 < h.room by omega]

theorem Lasts.frame (h : Lasts P) (hc : c ≠ 0) (i : ℕ) : (2 : ℤ) ^ i • frame hc P ≠ 0 := by simpa [← map_zsmul] using h i
theorem Fine.frame (h : Fine P Q) (hc : c ≠ 0) : frame hc P ≠ frame hc Q ∧ frame hc P ≠ -frame hc Q :=
  ⟨fun e => h.1 (sub_eq_zero.2 ((NistP.frame hc).injective e)), fun e => h.2 (eq_neg_iff_add_eq_zero.1 ((NistP.frame hc).injective (e.trans (map_neg ..).symm)))⟩
/-- On the curve over 2F -/
theorem Over.frame {t} (h : Over F P t) (hc : 2 * F ≠ 0) : IsAff (frame hc P) (4 * t.1) (4 * t.2) := by
  obtain ⟨x, y, a, rfl⟩ := h
  convert (frame_isAff_iff hc).2 a using 1 <;> ring
theorem Over.of_frame (hc : 2 * F ≠ 0) {x y Z : K} (h : IsAff (NistP.frame hc P) x y) : Over (F * (2 * Z)) P (x * Z ^ 2, 2 * (y * Z ^ 3)) :=
  ⟨_, _, isAff_of_scaleEquiv hc rfl rfl h, by have := left_ne_zero_of_mul hc; have := right_ne_zero_of_mul hc; simp only [Prod.mk.injEq]; constructor <;> field_simp⟩

end NistP.SmallBase
