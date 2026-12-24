import NistP.Protocol.VartimeHalfOnly521
import NistP.Protocol.UndecidedDefs
import NistP.Spec.P384
/-! # A routine that never decides is refused by `Seldom2` and `Seldom4` -/
namespace NistP.Vartime
open Finset
variable {C : Curve}

theorem exists_scalar_notMem (S : Finset C.S) (h : #S < C.n) : ∃ a, a ∉ S := by
  by_contra k
  push Not at k
  have : S = univ := eq_univ_iff_forall.2 k
  rw [this, card_univ, ZMod.card] at h
  exact lt_irrefl _ h

/-- STATUS: A routine for `a G + b P` that is always inconclusive fails `Seldom2` for all counts below `n - 1`. -/
theorem not_seldom2_never {E N : ℕ} (hE : E < C.n) (hN : N + 1 < C.n) : ¬ Seldom2 (never (C := C)) E N := by
  classical
  rintro ⟨bad, c, h⟩
  obtain ⟨a, ha⟩ := exists_scalar_notMem bad (c.trans_lt hE)
  obtain ⟨S, cS, h⟩ := h a ha a ha
  haveI := Fintype.ofFinite C.Point
  have : ∃ P, P ∉ insert (0 : C.Point) S := by
    by_contra k
    push Not at k
    have e : insert (0 : C.Point) S = univ := eq_univ_iff_forall.2 k
    have l := card_insert_le (0 : C.Point) S
    rw [e, card_univ, ← Nat.card_eq_fintype_card, C.card_eq] at l
    omega
  obtain ⟨P, hP⟩ := this
  rw [mem_insert, not_or] at hP
  exact h P hP.2 hP.1 rfl

/-- One relation `r₁ p + r₂ q + r₃ = 0` holds for at most `n` pairs, so `M` of them miss a pair of non-zero scalars if `M + 2 < n`. -/
theorem exists_pair (S : Finset (C.S × C.S × C.S)) (h0 : 0 ∉ S) (h : #S + 2 < C.n) :
    ∃ p q : C.S, p ≠ 0 ∧ q ≠ 0 ∧ ∀ r ∈ S, r.1 * p + r.2.1 * q + r.2.2 ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := exists_scalar_notMem (insert 0 (S.image fun r => -r.2.2 / r.1))
    ((card_insert_le ..).trans_lt (by have := card_image_le (s := S) (f := fun r : C.S × C.S × C.S => -r.2.2 / r.1); omega))
  obtain ⟨q, hq⟩ := exists_scalar_notMem (insert 0 (S.image fun r => -(r.1 * p + r.2.2) / r.2.1))
    ((card_insert_le ..).trans_lt (by have := card_image_le (s := S) (f := fun r : C.S × C.S × C.S => -(r.1 * p + r.2.2) / r.2.1); omega))
  rw [mem_insert, not_or] at hp hq
  refine ⟨p, q, hp.1, hq.1, fun r m e => ?_⟩
  by_cases b : r.2.1 = 0
  · by_cases a : r.1 = 0
    · exact h0 (by have : r = 0 := Prod.ext a (Prod.ext b (by simpa [a, b] using e)); exact this ▸ m)
    · exact hp.2 (mem_image.2 ⟨r, m, by rw [b] at e; field_simp; linear_combination -e⟩)
  · exact hq.2 (mem_image.2 ⟨r, m, by field_simp; linear_combination -e⟩)

/-- STATUS: A sum of four multiples that is always inconclusive fails `Seldom4` on every domain with an element, for all counts below `n - 2`. -/
theorem not_seldom4_never {h M : ℕ} {dom} {k₀ k₁ : ℤ} {τ} (d : dom k₀ k₁ τ) (hM : M + 2 < C.n) :
    ¬ Seldom4 (C := C) h (fun _ _ _ _ _ _ _ => (0, 0, 0)) dom M := by
  intro H
  obtain ⟨S, c, h0, H⟩ := H k₀ k₁ τ d
  obtain ⟨p, q, hp, hq, k⟩ := exists_pair S h0 (by omega)
  have nz : ∀ {a : C.S}, a ≠ 0 → a • C.G ≠ 0 := fun ha e => (smul_eq_zero.1 e).elim ha C.G_ne_zero
  obtain ⟨r, m, e⟩ := H ((τ.1 - k₀ : ℤ) * p + (τ.2.1 - k₁ : ℤ) * q + (τ.2.2 : ℤ)) (p • C.G) (q • C.G) (nz hp) (nz hq)
    (by simp only [← Curve.intCast_smul]; push_cast; module) rfl
  exact nz (k r m) (by rw [← e]; module)

/-- The counts and domains of the theorems on P-384 are of this kind. -/
theorem never384 : ¬ Seldom2 (never (C := P384)) 4 240 ∧ ¬ Seldom2 (never (C := P384)) (2 ^ 23) (2 ^ 48) ∧
    ¬ Seldom4 (C := P384) 192 (fun _ _ _ _ _ _ _ => (0, 0, 0)) (oddDom 192) (2 ^ 224) :=
  ⟨not_seldom2_never (by decide +kernel) (by decide +kernel), not_seldom2_never (by decide +kernel) (by decide +kernel),
    not_seldom4_never (k₀ := 1) (k₁ := 1) (τ := (1, 0, 0)) (by unfold oddDom; decide +kernel) (by decide +kernel)⟩

/-- So are those on P-521. -/
theorem never521 : ¬ Seldom2 (never (C := P521)) 2 352 ∧ ¬ Seldom2 (never (C := P521)) (2 ^ 262) (2 ^ 61) ∧
    ¬ Seldom4 (C := P521) 260 (fun _ _ _ _ _ _ _ => (0, 0, 0)) (oddDom 261) (2 ^ 302) :=
  ⟨not_seldom2_never (by decide +kernel) (by decide +kernel), not_seldom2_never (by decide +kernel) (by decide +kernel),
    not_seldom4_never (k₀ := 1) (k₁ := 1) (τ := (1, 0, 0)) (by unfold oddDom; decide +kernel) (by decide +kernel)⟩

end NistP.Vartime
