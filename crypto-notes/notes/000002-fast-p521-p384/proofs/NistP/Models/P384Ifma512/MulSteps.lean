import NistP.Models.P384Ifma512.MulDefs
import NistP.Models.Common.Frame
import NistP.Scalar.Merge

/-!
# P-384, 512-bit IFMA: the steps of the accumulator
-/
namespace NistP.Models.P384Ifma512
open NistP.Formulas

section Field
variable {F : Type} [Field F] [DecidableEq F] {a b : F}

/-- The state stands for `A` on the curve at the scale `f`. -/
def Holds (A : Pt a b) (f : F) (s : St F) : Prop := Rep.jacLine3 A s.T s.N (s.Z * f) s.D s.S s.l

theorem line3_frame {f : F} (hf : f ≠ 0) {A : Pt a b} {T N Z D S l : F} :
    Rep.jacLine3 (frameHom hf A) T N Z D S l ↔ Rep.jacLine3 A T N (Z * f) D S l := by
  constructor
  · rintro ⟨x', y', h, hZ, rfl, rfl, e⟩
    obtain ⟨x, y, h', rfl, rfl⟩ := isAff_of_frameHom hf h
    exact ⟨x, y, h', mul_ne_zero hZ hf, by ring, by ring, by linear_combination e⟩
  · rintro ⟨x, y, h, hZ, rfl, rfl, e⟩
    exact ⟨_, _, frameHom_isAff hf h, left_ne_zero_of_mul hZ, by ring, by ring, by linear_combination e⟩

omit [DecidableEq F] in
theorem Holds.frame_ne {A : Pt a b} {f : F} {s : St F} (h : Holds A f s) : f ≠ 0 := by
  obtain ⟨_, _, _, h, _⟩ := h
  exact right_ne_zero_of_mul h

omit [DecidableEq F] in
theorem dbl_Z (s : St F) : (dbl s).Z = s.N * s.Z := rfl

omit [DecidableEq F] in
theorem Holds.one {A : Pt a b} {f : F} {s : St F} (h : Holds A f s) :
    Holds A (s.Z * f) { s with Z := 1 } := by
  unfold Holds; rw [one_mul]; exact h

omit [DecidableEq F] in
theorem Holds.triple {A : Pt a b} {f : F} {s : St F} (h : Holds A f s) {z : F} (e : z = s.Z * f) :
    Rep.jacTriple A s.T s.N z := by
  obtain ⟨x, y, h, hZ, e1, e2, -⟩ := h
  exact ⟨x, y, h, e ▸ hZ, e ▸ e1, e ▸ e2⟩

omit [DecidableEq F] in
theorem Holds.triple_neg {A : Pt a b} {f : F} {s : St F} (h : Holds (-A) f s) {z : F} (e : z = s.Z * f) :
    Rep.jacTriple A s.T (-s.N) z := by
  obtain ⟨x, y, h, hZ, e1, e2, -⟩ := h
  subst e
  exact ⟨x, -y, neg_neg A ▸ h.neg, hZ, e1, by rw [e2]; ring⟩

variable (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)
include h₂ h₃

theorem Holds.dbl {A : Pt a b} {f : F} {s : St F} (h : Holds A f s) (hA : (2 : ℤ) • A ≠ 0) :
    Holds ((-2 : ℤ) • A) f (dbl s) := by
  have hf := h.frame_ne
  obtain ⟨T, N, Z, D, l, e⟩ := dbl_line3_5m3s.shape s.T s.N s.Z s.D s.S s.l
  have := dbl_line3_5m3s.correct h₂ h₃ ((line3_frame hf).2 h) e
    (by rwa [← map_zsmul, ne_eq, frameHom_eq_zero])
  rw [← map_zsmul, line3_frame] at this
  simp only [Holds, P384Ifma512.dbl, e]; exact this

theorem Holds.add {A E : Pt a b} {f : F} {s : St F} {t : F × F} (h : Holds A f s)
    (hE : Rep.jacTriple18 E t.1 t.2 f) (ok : AddOk A E) : Holds (-(A + E)) f (add s t) := by
  have hf := h.frame_ne
  obtain ⟨T, N, Z, D, S, l, e⟩ := madd_line_tripled_8m3s.shape s.T s.N s.Z t.1 t.2
  have hA : Rep.jacTriple (frameHom hf A) s.T s.N s.Z := by
    obtain ⟨x, y, h, hZ, e1, e2, -⟩ := (line3_frame hf).2 h
    exact ⟨x, y, h, hZ, e1, e2⟩
  have hT : Rep.affTriple (frameHom hf E) t.1 t.2 := by
    obtain ⟨x, y, h, -, e1, e2⟩ := hE
    exact ⟨_, _, frameHom_isAff hf h, by rw [e1]; ring, by rw [e2]; ring⟩
  have := madd_line_tripled_8m3s.correct h₂ h₃ hA hT e (fun h => ok.ne (frameHom_injective hf h))
    (fun h => ok.ne_neg (frameHom_injective hf (by rw [h, map_neg])))
  rw [← map_neg, ← map_sub, line3_frame, ← neg_add'] at this
  simp only [Holds, P384Ifma512.add, e]; exact this

variable {n : ℕ} {P : Pt a b} (hP : addOrderOf P = n) (hn : n % 2 = 1)
include hP hn

theorem Holds.dbl_mul {c : ℤ} {f : F} {s : St F} (h : Holds (c • P) f s) (hc : NzMod n c) :
    Holds ((-2 * c) • P) f (P384Ifma512.dbl s) := by
  rw [mul_smul]
  exact h.dbl h₂ h₃ (by rw [← mul_smul]; exact (nzMod_iff hP _).1 (hc.two_mul hn))

theorem Holds.dbl_pair {c : ℤ} {f : F} {s : St F} (h : Holds (c • P) f s) (hc : NzMod n c) (i : ℕ) :
    Holds ((2 ^ (2 * i) * c) • P) f (P384Ifma512.dbl^[2 * i] s) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have h1 := hc.two_pow_mul hn (2 * i)
    have := (ih.dbl_mul h₂ h₃ hP hn h1).dbl_mul h₂ h₃ hP hn (by rw [neg_mul]; exact (h1.two_mul hn).neg)
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    convert this using 2; ring

/-- One window: `2 i` doublings and an addition. -/
theorem Holds.window {c d : ℤ} {f : F} {s : St F} {t : F × F} {τ : Bool} (i : ℕ)
    (h : Holds ((sgn τ * c) • P) f s) (hE : Rep.jacTriple18 ((sgn τ * d) • P) t.1 t.2 f)
    (ok : NzMod n c ∧ AddOkZ n (2 ^ (2 * i) * c) d) :
    Holds ((sgn (!τ) * (2 ^ (2 * i) * c + d)) • P) f (P384Ifma512.add (P384Ifma512.dbl^[2 * i] s) t) := by
  have h1 := h.dbl_pair h₂ h₃ hP hn (ok.1.sgn_mul τ) i
  rw [mul_left_comm] at h1
  have := h1.add h₂ h₃ hE ((addOkZ_iff hP _ _).1 (ok.2.sgn_mul τ τ))
  rwa [← add_smul, ← neg_smul, ← mul_add, ← neg_mul, ← sgn_not] at this

end Field
end NistP.Models.P384Ifma512
