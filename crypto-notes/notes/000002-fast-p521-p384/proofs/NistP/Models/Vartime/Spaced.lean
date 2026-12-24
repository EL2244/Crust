import NistP.Models.Link.PointSound
/-! # Operands that are neither equal nor opposite, as points and as combinations of registers -/
namespace NistP.Models.Vartime
open NistP.Link NistP.Sched

variable {A : Type} [AddCommGroup A]

/-- Neither equal nor opposite. -/
def Spaced (P Q : A) : Prop := P - Q ≠ 0 ∧ P + Q ≠ 0

theorem Spaced.ne {P Q : A} (h : Spaced P Q) : P ≠ Q ∧ P ≠ -Q :=
  ⟨fun e => h.1 (sub_eq_zero.2 e), fun e => h.2 (by rw [e, neg_add_cancel])⟩

def diffSum {α : Type} [Add α] [Sub α] (u v : α) : List α := [u - v, u + v]

theorem not_dvd {n : ℕ} {c : ℤ} (h0 : c ≠ 0) (h : c.natAbs < n) : ¬ (n : ℤ) ∣ c := fun d =>
  h0 (Int.eq_zero_of_abs_lt_dvd d (by rw [← Int.natCast_natAbs]; exact_mod_cast h))

def pm (u v : PLin) : List PLin := [u ++ scale (-1) v, u ++ v]

theorem pm_ne {E : List A} {u v : PLin} (h : Spaced (Lin.eval E u) (Lin.eval E v)) : ∀ l ∈ pm u v, Lin.eval E l ≠ 0 := by
  intro l hl
  simp only [pm, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · rw [eval_append, eval_scale, neg_one_zsmul, ← sub_eq_add_neg]; exact h.1
  · rw [eval_append]; exact h.2

/-- Horner's rule in base `b` over `t` lanes from lane `j` on. -/
def above (b : ℤ) (lane : ℕ → PLin) : ℕ → ℕ → PLin
  | 0, _ => []
  | t + 1, j => scale b (above b lane t (j + 1)) ++ lane j

theorem eval_above {E : List A} {b : ℤ} {lane : ℕ → PLin} {S : ℕ → A} {m : ℕ}
    (hS : ∀ j, j + 1 < m → S j = b • S (j + 1) + Lin.eval E (lane j)) (top : S (m - 1) = Lin.eval E (lane (m - 1))) :
    ∀ t j, t + 1 + j = m → Lin.eval E (above b lane (t + 1) j) = S j
  | 0, j, h => by
    obtain rfl : j = m - 1 := by omega
    rw [above, above, eval_append, eval_scale, top]; simp [Lin.eval]
  | t + 1, j, h => by rw [above, eval_append, eval_scale, eval_above hS top t (j + 1) (by omega), hS j (by omega)]

end NistP.Models.Vartime
