import Ml87.Glaze.Moulin.Proof.Engine.FactsCong
import Ml87.Glaze.Moulin.Proof.Engine.FormProg
-- A copy of `Moulin.Proof.Engine.FormAlgRing`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {N : ℕ} {x y : O}

abbrev Mod (N : ℕ) := O ⧸ Ideal.span {(N : O)}
def red (N : ℕ) : O →+* Mod N := Ideal.Quotient.mk _
theorem cong_iff_red : Cong N x y ↔ red N x = red N y := by
  rw [cong_iff_smul, red, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, by rw [hz, zsmul_eq_mul, Int.cast_natCast, mul_comm]⟩
  · rintro ⟨z, hz⟩; exact ⟨z, by rw [← hz, zsmul_eq_mul, Int.cast_natCast, mul_comm]⟩
theorem red_smul (a : ℤ) (x : O) : red N (a • x) = (a : Mod N) * red N x := by
  rw [zsmul_eq_mul, map_mul, map_intCast]
theorem red_cen (N : ℕ) (x : O) : red N (cen N x) = red N x := cong_iff_red.1 (cong_cen N x)
theorem red_pos (N : ℕ) (x : O) : red N (pos N x) = red N x := cong_iff_red.1 (cong_pos N x)
theorem red_of_dvd {M : ℕ} (h : M ∣ N) (hx : red N x = red N y) : red M x = red M y :=
  cong_iff_red.1 ((cong_iff_red.2 hx).of_dvd h)
theorem nth_lt {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) {i : ℕ} (h : i < n) : nth v i = v ⟨i, h⟩ := by
  simp only [nth, h, dite_true]
theorem upload_cong (up : O) : Cong Q ((π0 : ℤ) • upload up) (up - cen π0 (pos Q up)) := by
  set y := pos Q up - cen π0 (pos Q up) with hy
  have h0 : Cong π0 y 0 := by
    rw [cong_iff_red, hy, map_sub, red_cen, map_zero, sub_self]
  have h1 : (π0 : ℤ) • onCo (· / (π0 : ℤ)) y = y := ext_co fun i hi => by
    rw [co_smul, co_onCo, if_pos hi]
    have := (cong_iff _ _ _).1 h0 i
    rw [co_zero] at this
    exact Int.mul_ediv_cancel' (Int.modEq_zero_iff_dvd.1 this)
  obtain ⟨z, hz⟩ := (cong_iff_smul ..).1 (cong_pos (π1 * π2 * π3) (onCo (· / (π0 : ℤ)) y))
  have h2 : Cong Q ((π0 : ℤ) • upload up) y := (cong_iff_smul ..).2 ⟨z, by
    rw [← h1, upload, ← hy, ← smul_sub, hz, smul_smul]; congr 1⟩
  rw [cong_iff_red] at h2 ⊢
  rw [h2, hy, map_sub, map_sub, red_pos]

attribute [local irreducible] cen pos upload
section
variable {D : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O}
theorem Read.ka (h : Read D j a m R) (r : Fin 1) :
    red QK (D.V (.ka r)) = red QK (D.s.ka r * (a.b 0 + R .sk) + nth a.b (2 + r) + R (.e0 r)) := by
  obtain ⟨-, rfl, keys, rfl⟩ := h
  have e : red QK (a.msg D j (.ka r)) = red QK (D.s.ka r * a.b 0 + nth a.b (2 + r)) := by
    show red QK (pos QK _) = _; rw [red_pos]; simp only [padded, Pi.zero_apply, add_zero]; rfl
  simp only [Scene.rest, map_add, map_mul, red_cen, map_sub, e]; ring
theorem Read.kb (h : Read D j a m R) (r : Fin 1) :
    red QK (D.V (.kb r)) = red QK (Γ • (a.b 0 + R .sk) - D.s.ka r * (a.b 1 + R .uk) + nth a.b (3 + r) + R (.e1 r)) := by
  obtain ⟨-, rfl, keys, rfl⟩ := h
  have e : red QK (a.msg D j (.kb r)) = red QK (Γ • (a.b 0) - D.s.ka r * a.b 1 + nth a.b (3 + r)) := by
    show red QK (pos QK _) = _; rw [red_pos]; simp only [padded, Pi.zero_apply, add_zero]; rfl
  simp only [Scene.rest, map_add, map_mul, red_cen, map_sub, e, red_smul]; ring
theorem Read.ph (h : Read D j a m R) {k : Fin 176} (hk : k ∈ D.cts) :
    red Q (D.phase (a.sec j) k + R (.ph k)) = red Q (D.ct k - D.s.a k * (a.b 0 + R .sk)) := by
  obtain ⟨-, rfl, keys, rfl⟩ := h
  have e : red Q ((π0 : ℤ) • a.msg D j (.ct k)) = red Q (D.s.a k * a.b 0 + a.n k - res D (a.sec j) k) := by
    rw [show a.msg D j (.ct k) = upload (D.s.a k * a.b 0 + a.n k + 0) from if_pos hk, add_zero]
    exact cong_iff_red.1 (upload_cong _)
  have e' : D.phase (a.sec j) k = a.n k - res D (a.sec j) k := rfl
  simp only [Scene.rest, Scene.ct, map_add, map_sub, map_mul, red_cen, red_smul, e'] at e ⊢
  linear_combination -e
end
end Moulin.Engine.Hiding
