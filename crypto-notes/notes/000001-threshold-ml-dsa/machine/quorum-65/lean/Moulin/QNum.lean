import Moulin.QStmt
import Moulin.JNum
import Model.S2.SharpJ
/-! The factors and the small terms against superposition queries. -/
namespace Threshold.Moulin
open E2E.RO E2E.S2
set_option exponentiation.threshold 600

theorem pow_le_inv {x c : Rat} {m : Nat} (hx : 0 ≤ x) (h : m * x ≤ c) (hc : c < 1) : (1 + x) ^ m * (1 - c) ≤ 1 := by
  have p : (0 : Rat) ≤ (1 + x) ^ m := Rat.pow_nonneg (by grind)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind) p) (pow_mul_le hx m)
theorem pow_frac {m a k d : Nat} (ha : 0 < a) (hm : m ≤ k * a) (hd : k < d) :
    0 ≤ (1 + (d * a : Rat)⁻¹) ^ m ∧ (1 + (d * a : Rat)⁻¹) ^ m * (d - k) ≤ d := by
  have a0 : (0 : Rat) < a := Rat.natCast_pos.2 ha
  have d0 : (0 : Rat) < d := Rat.natCast_pos.2 (by omega)
  have x0 : (0 : Rat) ≤ (d * a : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos d0 a0))
  have e : (d * a : Rat) * (d * a : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos d0 a0))
  have e' : (d : Rat) * (d : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt d0)
  have h1 : (m : Rat) ≤ k * a := by have := Rat.natCast_le_natCast.2 hm; rwa [Rat.natCast_mul] at this
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 x0
  have h3 : (k : Rat) < d := Rat.natCast_lt_natCast.2 hd
  have h4 : (k : Rat) * a * (d * a : Rat)⁻¹ = k * (d : Rat)⁻¹ := by grind
  have h5 : (k : Rat) * (d : Rat)⁻¹ < 1 := by
    have := Rat.mul_lt_mul_of_pos_right h3 (Rat.inv_pos.2 d0); grind
  have b := Rat.mul_le_mul_of_nonneg_right (pow_le_inv x0 (h4 ▸ h2) h5) (Rat.le_of_lt d0)
  rw [Rat.mul_assoc, show (1 - (k : Rat) * (d : Rat)⁻¹) * d = d - k by grind, Rat.one_mul] at b
  exact ⟨Rat.pow_nonneg (Rat.add_nonneg (by decide) x0), b⟩
theorem mul_le_two {a b c d : Rat} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ c) (h' : b ≤ d) : a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hb) (Rat.mul_le_mul_of_nonneg_left h' hc)
theorem two_fac {A B : Rat} (b : 0 ≤ B) (h : A * (128 - 1) ≤ 128) (h' : B * (128 - 1) ≤ 128) : (1 + 1 / 64) * (A * B) ≤ 21 / 20 := by
  have z := mul_le_two (a := A) (c := 128 / 127) (d := 128 / 127) b (by decide +kernel) (by grind) (by grind)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left z (by decide +kernel)) (by decide +kernel)
theorem three_fac {A B C : Rat} (b : 0 ≤ B) (c : 0 ≤ C) (h : A * (128 - 3) ≤ 128) (h' : B * (2 ^ 15 - 510) ≤ 2 ^ 15) (h'' : C * (128 - 1) ≤ 128) :
    A * B * C ≤ 21 / 20 := by
  have z := mul_le_two (a := A) (c := 128 / 125) (d := 32768 / 32258) b (by decide +kernel) (by grind) (by grind)
  exact Rat.le_trans (mul_le_two (d := 128 / 127) c (by decide +kernel) z (by grind)) (by decide +kernel)
theorem facD_le {q N a : Nat} (ha : 0 < a) (hq : q ≤ a) (hN : N ≤ a) :
    0 < facD (128 * a : Rat)⁻¹ (128 * a : Rat)⁻¹ q N ∧ (1 + 1 / 64) * facD (128 * a : Rat)⁻¹ (128 * a : Rat)⁻¹ q N ≤ 21 / 20 := by
  have x := pow_frac (m := q) (k := 1) (d := 128) ha (by omega) (by decide)
  have y := pow_frac (m := N) (k := 1) (d := 128) ha (by omega) (by decide)
  simp only [Rat.natCast_ofNat] at x y
  have p : (0 : Rat) < 1 + (128 * a : Rat)⁻¹ := by
    have := Rat.inv_pos.2 (Rat.mul_pos (show (0 : Rat) < 128 by decide) (Rat.natCast_pos.2 ha)); grind
  exact ⟨Rat.mul_pos (Rat.pow_pos p) (Rat.pow_pos p), two_fac y.1 x.2 y.2⟩
theorem facB_le {q N a n : Nat} (ha : 0 < a) (hq : q ≤ a) (hN : N ≤ a) :
    0 ≤ facB (128 * a : Rat)⁻¹ (2 ^ 15 * (n + 1 : Nat) : Rat)⁻¹ (128 * a : Rat)⁻¹ q (255 * n) N ∧
      facB (128 * a : Rat)⁻¹ (2 ^ 15 * (n + 1 : Nat) : Rat)⁻¹ (128 * a : Rat)⁻¹ q (255 * n) N ≤ 21 / 20 := by
  have x := pow_frac (m := 2 * q + N) (k := 3) (d := 128) ha (by omega) (by decide)
  have y := pow_frac (m := 2 * (255 * n)) (a := n + 1) (k := 510) (d := 2 ^ 15) (by omega) (by omega) (by decide)
  have w := pow_frac (m := N) (k := 1) (d := 128) ha (by omega) (by decide)
  simp only [Rat.natCast_ofNat, Rat.natCast_pow] at x y w
  exact ⟨Rat.mul_nonneg (Rat.mul_nonneg x.1 y.1) w.1, three_fac y.1 w.1 x.2 y.2 w.2⟩
theorem seedQ_le (q n : Nat) : 21 / 20 * (159 / 100 * E2E.QM.seedQ (8 * n) q (q + 2 ^ 31 * n + 600 * (2 * n)) (2 ^ 18 * (2 * n))) ≤
    seedsQ q (q + 2 ^ 32 * (n + 1)) n := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  unfold E2E.QM.seedQ E2E.QM.hidT seedsQ
  generalize hx : q + 2 ^ 31 * n + 600 * (2 * n) + 1280 * (2 ^ 18 * (2 * n)) + 12 = x
  generalize ha : q + 2 ^ 32 * (n + 1) = a
  have h1 : (x : Rat) ≤ a := Rat.natCast_le_natCast.2 (by omega)
  have s1 : (n : Rat) * x ≤ n * a := Rat.mul_le_mul_of_nonneg_left h1 (z n)
  have s2 : (x : Rat) * x ≤ a * a := mul_le_two (z x) (z a) h1 h1
  have s3 := Rat.mul_le_mul_of_nonneg_left s2 (z n)
  have s4 := Rat.mul_nonneg (z n) (z n)
  have s5 := Rat.mul_nonneg (z x) (z x)
  have s6 := Rat.mul_nonneg (z n) s5
  have s7 := Rat.mul_nonneg (z n) (z x)
  have s8 := Rat.mul_nonneg (z q) (z q)
  have s9 := Rat.mul_nonneg (z n) s8
  have := Rat.mul_nonneg (z n) (z q)
  have := z n; have := z q; have := z x
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind
/-- All small terms, for a = q + 2^32 (n + 1). -/
theorem smallQ_le {γ : Rat} (hγ : 0 ≤ γ) (q n c g : Nat) :
    let a : Nat := q + 2 ^ 32 * (n + 1); let r : Nat := q + 2 ^ 31 * n; let N : Nat := r + 2 ^ 15 * (2 * n)
    let e₁ := (128 * a : Rat)⁻¹; let e₂ := (2 ^ 15 * (n + 1 : Nat) : Rat)⁻¹
    21 / 20 * (g * (159 / 100 * E2E.QM.coll (8 * n) q (r + 600 * (2 * n)) (2 ^ 18 * (2 * n))) + n * (1 / 2 ^ 384) + collP q N +
        errS γ e₁ e₂ e₁ q r N (2 ^ 15 * (2 * n)) (256 * (2 * n))) + errD γ e₁ e₁ q N c (255 * n) +
      (4 * ((r + 40 : Nat) : Rat) ^ 2 / 2 ^ 400 + 1 / 2 ^ 279 + (1 + 1 / 64) * (4 * ((q + N + 4 : Nat) : Rat) ^ 3 / 2 ^ 512) +
        (1 + (1 / 64 : Rat)⁻¹) * (((r + 2 ^ 10 : Nat) : Rat) / 2 ^ 142) ^ 2) ≤ deltaQ γ q a n c g := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have m := @Rat.mul_nonneg
  have sd := Rat.mul_le_mul_of_nonneg_left (seedQ_le q n) (z g)
  simp only [E2E.QM.coll, deltaQ]
  generalize E2E.QM.seedQ _ _ _ _ = s₁ at sd ⊢
  generalize seedsQ _ _ _ = s₂ at sd ⊢
  simp only [collP, errS, errD, δBox, Rat.inv_inv, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat,
    show (1 / 64 : Rat)⁻¹ = 64 by decide +kernel]
  have hq := z q; have hn := z n; have hg := z g; have hc := z c
  generalize (q : Rat) = Q at *
  generalize (n : Rat) = x at *
  generalize (g : Rat) = G at *
  generalize (c : Rat) = C at *
  have a1 := m hq hq; have a2 := m hq hn; have a3 := m hn hn
  have b1 := m a1 hq; have b2 := m a1 hn; have b3 := m a2 hn; have b4 := m a3 hn
  have := m hg hq; have := m hg hn; have := m hg a1; have := m hg a2; have := m hg a3
  have := m hg b1; have := m hg b2; have := m hg b3; have := m hg b4
  have := m (m hc hn) hγ; have := m a2 hγ; have := m a3 hγ; have := m hn hγ
  grind
theorem finalQ {s s' X Y x fD fB y k eD l c₄ t u v D : Rat} (h1 : s ≤ s' + u) (h2 : s' ≤ X + v) (h3 : X ≤ (1 + 1 / 64) * Y + t)
    (h4 : Y ≤ x + c₄) (x0 : 0 ≤ x) (h5 : x ≤ fD * (fB * (y + l) + k + eD)) (d0 : 0 < fD) (d1 : (1 + 1 / 64) * fD ≤ 21 / 20)
    (b0 : 0 ≤ fB) (b1 : fB ≤ 21 / 20) (y0 : 0 ≤ y + l) (r0 : 0 ≤ u + v + (1 + 1 / 64) * c₄ + t)
    (h6 : 21 / 20 * l + eD + (u + v + (1 + 1 / 64) * c₄ + t) ≤ D) : s ≤ 21 / 20 * (21 / 20 * y + k + D) := by
  have z : 0 ≤ fB * (y + l) + k + eD := by
    refine Rat.not_lt.1 fun c => ?_
    have := Rat.mul_pos d0 (show 0 < -(fB * (y + l) + k + eD) by grind)
    grind
  have a := Rat.mul_le_mul_of_nonneg_right d1 z
  have b := Rat.mul_le_mul_of_nonneg_right b1 y0
  grind
end Threshold.Moulin
