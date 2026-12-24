import MoulinUnaided.Proof.EngineWitness.CtlCore
import MoulinUnaided.Proof.EngineWitness.CtlRoundDev
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl.Round
open Classical Finset
variable {G : Setup}

theorem omega_read {x A B : O} (h : Cong QK x (Γ • A + B)) (hB : 2 * (size B : ℤ) < Γ)
    (hA : 2 * (Γ * size A + size B) < (QK : ℤ)) : rounded Γ (cen QK x) = A ∧ cen QK x - Γ • rounded Γ (cen QK x) = B := by
  have := Sum.gap_read h le_rfl le_rfl hB hA
  exact ⟨this.2, by rw [this.2, this.1, add_sub_cancel_left]⟩
theorem answer_lk (D : Scene G) (γ : O) (r : Fin 1) : D.answer γ (.lk r) = rounded Γ (cen QK (D.V (.tau (.ko r)) +
    γ * D.V (.line (.ko r)) - (D.V (.kb r) * D.answer γ .sk + D.V (.ka r) * D.answer γ .uk + Γ • (0 : O)))) := rfl
section
attribute [local irreducible] pos
theorem sent_ka (τ : Tape G) (D : Scene G) (j : Party G) (γ : O) (r : Fin 1) :
    τ.sent D j γ (.ka r) = pos QK (D.s.ka r * τ.x.w .sk + τ.x.e0 r + 0) := rfl
theorem sent_kb (τ : Tape G) (D : Scene G) (j : Party G) (γ : O) (r : Fin 1) :
    τ.sent D j γ (.kb r) = pos QK (Γ • (τ.x.w .sk) - D.s.ka r * τ.x.w .uk + τ.x.e1 r + 0) := rfl
end
theorem size_mul_small {x y : O} {a b : ℕ} (hx : size x ≤ a) (hy : size y ≤ b) : size (x * y) ≤ 16384 * a * b :=
  (size_mul_le x y).trans (Nat.mul_le_mul ((len1_le x).trans (Nat.mul_le_mul_left _ hx)) hy)
theorem read_twice {mτ mko P A B S u zl err γ o e d : O} (hγ : ∀ y, size (γ * y) ≤ 32 * size y)
    (herr : Cong QK (mτ + γ * mko - (P + Γ • zl)) err) (hko : Cong QK mko (Γ • A + B)) (hP : Cong QK P (Γ • u + S))
    (serr : size err ≤ 27 * 2 ^ 45) (sA : size A ≤ 54 * 2 ^ 37) (sB : size B ≤ 54 * 2 ^ 37) (sS : size S ≤ 2 ^ 33)
    (su : size u ≤ 2 ^ 33) (szl : size zl ≤ 27 * 2 ^ 45) (sd : size d ≤ 1)
    (sm : 2 * (size (o + γ * e - Γ • d) : ℤ) ≤ Γ - 2 ^ 43) :
    rounded Γ (cen QK (Γ • rounded Γ (cen QK mτ) + o + γ * (Γ • A + e) - (P + Γ • (0 : O)))) = zl + d := by
  have h1 : Cong QK mτ (Γ • (zl - γ * A + u) + (err - γ * B + S)) := by
    have := (herr.sub ((Cong.refl QK γ).mul hko)).add (hP.add (Cong.refl QK (Γ • zl)))
    convert this using 1
    · ring
    · simp only [zsmul_eq_mul]; ring
  have sA' := hγ A; have sB' := hγ B
  have n1 := size_add_le (err - γ * B) S; have n2 := size_sub_le err (γ * B)
  have n3 := size_add_le (zl - γ * A) u; have n4 := size_sub_le zl (γ * A)
  have r1 := (omega_read h1 (by simp only [Γ]; omega) (by simp only [Γ, QK, π0, π1, π2]; omega)).1
  have h2 : Cong QK (Γ • rounded Γ (cen QK mτ) + o + γ * (Γ • A + e) - (P + Γ • (0 : O)))
      (Γ • (zl + d) + (o + γ * e - Γ • d - S)) := by
    rw [r1]
    have := (Cong.refl QK (Γ • (zl - γ * A + u) + o + γ * (Γ • A + e))).sub (hP.add (Cong.refl QK (Γ • (0 : O))))
    convert this using 1
    simp only [zsmul_eq_mul]; ring
  have n5 := size_sub_le (o + γ * e - Γ • d) S; have n6 := size_add_le zl d
  exact (omega_read h2 (by simp only [Γ] at sm n5 ⊢; omega) (by simp only [Γ, QK, π0, π1, π2] at sm n5 ⊢; omega)).1
variable {D : Scene G} {j : Party G} {τ : Tape G} {c : Coin3} {Δ : Moulin.Engine.Field G → O} (hO : OwnR) (h : Last D j τ c Δ)
  (hko : ∀ r, Δ (.line (.ko r)) = Γ • rounded Γ (cen QK (τ.sent D j (challenge c) (.line (.ko r)))) + rem -
    τ.sent D j (challenge c) (.line (.ko r)))
include hO h hko
theorem V_ko (r : Fin 1) : D.V (.line (.ko r)) = Γ • (τ.os r + τ.w (.lk r)) + rem := by
  obtain ⟨sA, B, sB, hB⟩ := h.ko_own hO r
  have r1 := (omega_read hB (by simp only [Γ]; omega) (by simp only [Γ, QK, π0, π1, π2]; omega)).1
  rw [h.V, hko, r1, add_sub_cancel]
theorem t14_ko : D.E1 ∧ ∀ r, D.Ω r = τ.os r + τ.w (.lk r) := by
  have key (r : Fin 1) := omega_read (x := D.V (.line (.ko r))) (A := τ.os r + τ.w (.lk r)) (B := rem)
    (by rw [V_ko hO h hko]; exact Cong.refl _ _) (by have := size_rem; simp only [Γ]; omega)
    (by have := size_rem; have := (h.ko_own hO r).1; simp only [Γ, QK, π0, π1, π2]; omega)
  refine ⟨fun r => ?_, fun r => (key r).1⟩
  have sA := (h.ko_own hO r).1; have sr := size_rem
  unfold Scene.Ω
  rw [(key r).2, (key r).1, h.two]
  constructor <;> omega
theorem answer_ko (hs : Sign (challenge c)) (hka : ∀ r, D.s.ka r = 0) (hΔ : ∀ r, Δ (.ka r) = 0)
    (htau : ∀ r, Δ (.tau (.ko r)) = Γ • rounded Γ (cen QK (τ.sent D j (challenge c) (.tau (.ko r)))) + off -
      τ.sent D j (challenge c) (.tau (.ko r))) (hc : Calmly D (challenge c) Δ (onLk fun _ => challenge c)) :
    D.answer (challenge c) = soloZ D (τ.sent D j (challenge c)) (challenge c) + onLk fun _ => challenge c := by
  have rest := fun p hp => h.answer_rest hO (p := p) hc hp
  funext p
  by_cases hp : ∀ r, p ≠ .lk r
  · exact rest p hp
  obtain ⟨r, rfl⟩ : ∃ r, p = .lk r := by simpa using hp
  obtain ⟨-, -, hb, -, hk⟩ := h.solo hO
  obtain ⟨sA, B, sB, hB⟩ := h.ko_own hO r
  generalize soloZ D (τ.sent D j (challenge c)) (challenge c) = z at hb hk rest ⊢
  let m := τ.sent D j (challenge c)
  have e1 : D.answer (challenge c) .sk = z .sk := (rest .sk (by simp)).trans (add_zero (z .sk))
  have e2 : D.answer (challenge c) .uk = z .uk := (rest .uk (by simp)).trans (add_zero (z .uk))
  have eτ : D.V (.tau (.ko r)) = Γ • rounded Γ (cen QK (m (.tau (.ko r)))) + off := by
    rw [h.V, htau, add_sub_cancel]
  have ka : Cong QK (D.V (.ka r)) (τ.x.e0 r) := by
    rw [h.V, hΔ, add_zero, sent_ka, hka, zero_mul, zero_add, add_zero]
    exact cong_pos QK _
  have kb : Cong QK (D.V (.kb r)) (Γ • (τ.x.w .sk) + τ.x.e1 r) := by
    rw [h.V, h.kb, add_zero, sent_kb, hka, zero_mul, sub_zero, add_zero]
    exact cong_pos QK _
  have hP : Cong QK (D.V (.kb r) * z .sk + D.V (.ka r) * z .uk)
      (Γ • ((τ.x.w .sk) * z .sk) + (τ.x.e1 r * z .sk + τ.x.e0 r * z .uk)) := by
    convert (kb.mul (Cong.refl QK (z .sk))).add (ka.mul (Cong.refl QK (z .uk))) using 1
    simp only [zsmul_eq_mul]; ring
  have ssk : size (z .sk) ≤ 4600 := by simpa using hb.2.1
  have suk : size (z .uk) ≤ 4600 := by simpa using hb.2.2.1
  have s1 := size_mul_small (h.ranged.keys r).2 ssk
  have s0 := size_mul_small (h.ranged.keys r).1 suk
  have s2 := size_mul_small (h.ranged.w .sk).2 ssk
  have s3 := size_add_le (τ.x.e1 r * z .sk) (τ.x.e0 r * z .uk)
  rw [answer_lk, e1, e2, eτ, V_ko hO h hko]
  exact read_twice (err := D.err (challenge c) m z (.ko r)) (size_gamma_mul c) (cong_cen QK _).symm hB hP (hk r).2 sA sB
    (by omega) (by omega) (hk r).1 (size_sign hs) (size_move hs)
end MoulinUnaided.Engine.Witness.Ctl.Round
