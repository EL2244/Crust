import Block.Engine.Proof.Witness.CtlCore
import Block.Engine.Proof.Witness.CtlQuad
import MoulinUnaided.Proof.EngineWitness.CtlRoundAns
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (size_gamma_mul)
export MoulinUnaided.Engine (Witness.Ctl.Round.Sign Witness.Ctl.Round.off Witness.Ctl.Round.omega_read
  Witness.Ctl.Round.read_twice Witness.Ctl.Round.rem Witness.Ctl.Round.size_move Witness.Ctl.Round.size_mul_small
  Witness.Ctl.Round.size_rem Witness.Ctl.Round.size_sign)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl.Round
open Classical Finset
variable {G : Setup}

theorem answer_lk (D : Scene G) (γ : O) (r : Fin 1) : D.answer γ (.lk r) = rounded Γ (cen QK (D.V (.tau (.ko r)) +
    γ * D.V (.line (.ko r)) - (D.V (.kb r) * D.answer γ .sk + D.V (.ka r) * D.answer γ .uk + Γ • (0 : O)))) := rfl
section
attribute [local irreducible] pos
theorem sent_ka (τ : Tape G) (D : Scene G) (j : Party G) (γ : O) (r : Fin 1) :
    τ.sent D j γ (.ka r) = pos QK (D.s.ka r * τ.x.w .sk + τ.x.e0 r + 0) := rfl
theorem sent_kb (τ : Tape G) (D : Scene G) (j : Party G) (γ : O) (r : Fin 1) :
    τ.sent D j γ (.kb r) = pos QK (Γ • (τ.x.w .sk) - D.s.ka r * τ.x.w .uk + τ.x.e1 r + 0) := rfl
end
variable {D : Scene G} {j : Party G} {τ : Tape G} {c : Coin3} {Δ : Field G → O} (hO : OwnR) (h : Last D j τ c Δ)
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
end MoulinBlock.Engine.Witness.Ctl.Round
