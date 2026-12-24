import ExactTest.Digits

/-! Rd and Lf, for q = Δ N. -/
open Finset
open scoped Classical
namespace ExactLinearTest
variable {q Δ N : ℕ}

/-- Rd(y; τ) = floor((y + τ mod q) / Δ). -/
def Rd (Δ τ : ℕ) (y : ZMod q) : ℕ := (y + τ).val / Δ
/-- Lf(b; τ) = Δ b + Δ/2 - τ. -/
def Lf (q Δ b τ : ℕ) : ZMod q := (Δ * b + Δ / 2 : ℕ) - τ

theorem Rd_lt [NeZero q] (hq : q = Δ * N) (τ : ℕ) (y : ZMod q) : Rd Δ τ y < N :=
  Nat.div_lt_of_lt_mul (hq ▸ ZMod.val_lt _)

theorem card_Rd [NeZero q] (hq : q = Δ * N) (τ : ℕ) {b : ℕ} (hb : b < N) :
    #{y : ZMod q | Rd Δ τ y = b} = Δ := by
  have hΔ : 0 < Δ := Nat.pos_of_mul_pos_right (hq ▸ NeZero.pos q)
  have hv : ∀ ρ < Δ, ((Δ * b + ρ : ℕ) : ZMod q).val = Δ * b + ρ := fun ρ h =>
    ZMod.val_cast_of_lt (by rw [hq]; nlinarith)
  refine Eq.trans ?_ (card_range Δ)
  refine card_nbij' (fun y => (y + τ).val % Δ) (fun ρ => ((Δ * b + ρ : ℕ) : ZMod q) - τ) ?_ ?_ ?_ ?_
  · intro y _; simpa using Nat.mod_lt _ hΔ
  · intro ρ h
    have h' : ρ < Δ := by simpa using h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [Rd, sub_add_cancel, hv ρ h', Nat.mul_add_div hΔ, Nat.div_eq_of_lt h', add_zero]
  · intro y h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    simp only [← h, Rd, Nat.div_add_mod, ZMod.natCast_zmod_val, add_sub_cancel_right]
  · intro ρ h
    have h' : ρ < Δ := by simpa using h
    simp only [sub_add_cancel, hv ρ h', Nat.mul_add_mod, Nat.mod_eq_of_lt h']

/-- Rd of a uniform value is uniform on [0, q/Δ), for every dither. -/
theorem Rd_uniform [NeZero q] (hq : q = Δ * N) (τ : ℕ) {b : ℕ} (hb : b < N) :
    prob (fun y : ZMod q => Rd Δ τ y = b) = 1 / N := by
  have hΔ : (0 : ℚ) < Δ := by exact_mod_cast Nat.pos_of_mul_pos_right (hq ▸ NeZero.pos q)
  rw [prob_eq, card_Rd hq τ hb, ZMod.card]
  have : (q : ℚ) = Δ * N := by exact_mod_cast hq
  rw [this, div_mul_eq_div_div, div_self hΔ.ne']

/-- (b, τ) ↦ Lf(b; τ) is a bijection onto Z_q. -/
theorem Lf_bij [NeZero q] (hq : q = Δ * N) :
    Function.Bijective fun x : Fin N × Fin Δ => Lf q Δ x.1 x.2 := by
  have hΔ : 0 < Δ := Nat.pos_of_mul_pos_right (hq ▸ NeZero.pos q)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card, hq, mul_comm]⟩
  rintro ⟨b, τ⟩ ⟨b', τ'⟩ h
  have h1 : ((Δ * b + τ' : ℕ) : ZMod q) = (Δ * b' + τ : ℕ) := by
    simp only [Lf] at h; push_cast at h ⊢; linear_combination h
  have lt : ∀ (b : Fin N) (τ : Fin Δ), Δ * b + τ < q := fun b τ => by
    rw [hq]; nlinarith [b.2, τ.2]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_cast_of_lt (lt _ _), ZMod.val_cast_of_lt (lt _ _)] at h2
  have h3 := congrArg (· % Δ) h2
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt τ.2, Nat.mod_eq_of_lt τ'.2] at h3
  have h4 : Δ * b = Δ * b' := by omega
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hΔ h4)) (Fin.ext h3.symm)

/-- The rounding error is at most Δ/2. -/
theorem Lf_Rd [NeZero q] (hΔ : 0 < Δ) (τ : ℕ) (y : ZMod q) :
    ∃ f : ℤ, 2 * |f| ≤ Δ ∧ Lf q Δ (Rd Δ τ y) τ = y + f := by
  have h1 := Nat.mod_lt (y + τ).val hΔ
  refine ⟨((Δ / 2 : ℕ) : ℤ) - (((y + τ).val % Δ : ℕ) : ℤ), ?_, ?_⟩
  · generalize (y + τ).val % Δ = ρ at h1
    rcases abs_cases (((Δ / 2 : ℕ) : ℤ) - (ρ : ℤ)) with h | h <;> omega
  · have h2 : ((Δ * ((y + τ).val / Δ) + (y + τ).val % Δ : ℕ) : ZMod q) = y + τ := by
      rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    rw [Lf, Rd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [Nat.cast_add] at h2 ⊢
    linear_combination h2

example : (Rd 8 3 (62 : ZMod 64), Lf 64 8 0 3) = (0, 1) := by decide +kernel

end ExactLinearTest
