import Rime.Counted.Proof.Library.SoundTerm
import Rime.Counted.Writes
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q α I' Q' α' : Type} {R : Q → Type} {ρ : ℕ} {ε : ℝ≥0∞}

theorem Close.of_alike [∀ x, Data (R x)] {p p' : Prog Q R α} (h : Alike p p') : Close ρ ε p p' :=
  .of_same fun _ g s => h.lawWith_eq g s
theorem Close.left [∀ x, Data (R x)] {p₀ p p' : Prog Q R α} (e : Alike p₀ p) (h : Close ρ ε p p') : Close ρ ε p₀ p' :=
  ((Close.of_alike (ε := 0) e).trans h).mono (add_zero _).le
theorem spends_more {o : Q → Bool} {P P' : α → ℕ → Prop} (H : ∀ a m, P a m → P' a m) :
    ∀ {t : Prog Q R α} {n : ℕ}, Law.Spends o t n P → Law.Spends o t n P'
  | .ret _, _, h => H _ _ h
  | .draw _ _, _, h => fun b hb => spends_more H (h b hb)
  | .ask _ _, _, h => ⟨h.1, fun r => spends_more H (h.2 r)⟩
theorem Charged.of_writes [Data Q] {o p m bad : Q → Bool} {fee : Q → ℕ} {out : α → ℕ} {a f b : ℕ}
    (hp : ∀ x, ¬ o x → p x → fee x ≤ a * (code x).size) (hm : ∀ x, ¬ o x → ¬ p x → m x ∧ (¬ bad x → fee x ≤ f)) :
    ∀ {t : Prog Q R α} {Λ n : ℕ}, Rime.Counted.Writes p t Λ → Law.Calls m t n → Law.Calls bad t 0 →
      Law.Spends (fun _ => false) t 0 (fun y _ => out y ≤ b) → Charged o fee out t (a * Λ + n * f + b)
  | .ret _, _, _, _, _, _, h => le_trans h (Nat.le_add_left _ _)
  | .draw _ _, _, _, w, h, h', h'' => fun c hc => of_writes hp hm (w c hc) (h c hc) (h' c hc) (h'' c hc)
  | .ask x k, Λ, n, ⟨w1, w2⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨_, h5⟩ => by
    have hb : bad x = false := by cases hx : bad x <;> simp_all
    simp only [hb, Bool.toNat_false, Nat.sub_zero] at h4 h5
    have next := fun r => of_writes hp hm (w2 r) (h2 r) (h4 r) (h5 r)
    have l1 := Nat.mul_le_mul_left a (Nat.sub_le Λ (if p x then (code x).size else 0))
    have l2 := Nat.mul_le_mul_right f (Nat.sub_le n (m x).toNat)
    change ite _ _ _
    split_ifs with hx
    · exact fun r => (next r).mono (by omega)
    · by_cases px : p x
      · have := hp x hx px
        simp only [px, if_true] at w1 next l1
        have e : a * (Λ - (code x).size) + a * (code x).size = a * Λ := by rw [← Nat.mul_add, Nat.sub_add_cancel w1]
        exact ⟨by omega, fun r => (next r).mono (by omega)⟩
      · obtain ⟨mx, hf⟩ := hm x hx px
        have := hf (by simp [hb])
        simp only [mx, Bool.toNat_true] at h1 next l2
        have e : (n - 1) * f + f = n * f := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
        exact ⟨by omega, fun r => (next r).mono (by omega)⟩
end Cost
