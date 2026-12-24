import Refine.RimeWider.Statement
import Rime.Witness.Live.Check
/-! # The key check passes one rest and refuses another, at each row -/
namespace Refine.RimeWider
open Common Finset
namespace Decide

theorem size_zero' {n : ℕ} : size (0 : Fin n → ℤ) = 0 := by
  simp [size]
theorem times_zero_left (b : Fin 256 → ℤ) (k : Fin 256) : Rime.times 0 b k = 0 := by
  simp [Rime.times]
theorem conj_zero : Rime.conj (0 : Fin 256 → ℤ) = 0 := by
  funext m; simp [Rime.conj]
theorem part_zero {n : ℕ} (l : Fin n) : Common.part (0 : Vec n ℤ) l = 0 := rfl

/-- On a matched table the zero rest passes once the variance exceeds the reserve. -/
theorem matched_zero {ρ : Row} {b d m : ℕ} {tab : List ℕ} (e : ρ.test = .matched b d m tab) (hV : AllLive.V₀ ≤ ρ.V) :
    KeyCheck ρ 0 := by
  simp only [KeyCheck, e]
  refine ⟨by rw [Prod.fst_zero, size_zero']; positivity, by rw [Prod.snd_zero, size_zero']; positivity, ?_, ?_⟩ <;>
    simp only [Prod.fst_zero, Prod.snd_zero, part_zero, conj_zero, times_zero_left, sum_const_zero, mul_zero, add_zero, sub_zero]
  · have : ((AllLive.V₀ : ℕ) : ℤ) ≤ ρ.V := by exact_mod_cast hV
    have h1 : (0 : ℤ) ≤ (ρ.V : ℤ) - AllLive.V₀ := by linarith
    positivity
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero]
    positivity
theorem times_const (K : ℤ) : Rime.times (fun _ => K) (Rime.conj fun _ => K) 0 = 256 * K ^ 2 := by
  rw [Rime.times, sum_congr rfl (g := fun _ => K ^ 2) fun e _ => by
    simp only [Rime.conj, Fin.le_zero_iff]; split_ifs <;> ring]
  simp
/-- A rest with 2^30 at each place of the first part lies within the range and leaves no room. -/
theorem matched_big {ρ : Row} {b d m : ℕ} {tab : List ℕ} (e : ρ.test = .matched b d m tab)
    (h : (32 * b ^ 2 * (ρ.V - AllLive.V₀) * ρ.D ^ 2 : ℤ) < 49 * d ^ 2 * (1280 * 2 ^ 60)) :
    ¬ KeyCheck ρ ((fun _ => 2 ^ 30, 0) : Pair) := by
  simp only [KeyCheck, e]
  rintro ⟨-, -, room, -⟩
  have e1 (l : Fin 5) : Common.part (fun _ : Fin (5 * 256) => (2 : ℤ) ^ 30) l = fun _ => 2 ^ 30 := rfl
  simp only [e1, times_const, part_zero, times_zero_left, sum_const, card_univ, Fintype.card_fin, smul_zero, mul_zero, add_zero,
    nsmul_eq_mul] at room
  push_cast at room
  linarith
theorem in_range : size (fun _ : Fin (5 * 256) => (2 : ℤ) ^ 30) ≤ 2 ^ 30 ∧ size (0 : Vec 6 ℤ) ≤ 2 ^ 30 :=
  ⟨Finset.sup_le fun _ _ => by norm_num, by rw [size_zero']; positivity⟩
theorem scaled_zero' : Rime.scaled 0 = 0 := by
  ext i <;> simp [Rime.scaled]
theorem own_zero {ρ : Row} {z nom tilt nb : ℕ} {off : ℤ} (e : ρ.test = .own z nom tilt off nb) (h : off + tilt + 1176 ≤ 0) :
    KeyCheck ρ 0 := by
  simp only [KeyCheck, e, scaled_zero']
  exact Rime.Live.check_zero nb nom tilt off h
theorem own_big {ρ : Row} {z nom tilt nb : ℕ} {off : ℤ} (e : ρ.test = .own z nom tilt off nb) :
    ¬ KeyCheck ρ ((fun _ => 2 ^ nb, 0) : Pair) := by
  simp only [KeyCheck, e, Rime.keyCheck, Rime.scaled, Bool.and_eq_true, not_and]
  intro h
  exact absurd ((of_decide_eq_true h).1 0).2 (lt_irrefl _)

end Decide
open Decide

theorem Witness.decides : Decides := by
  intro ρ hρ
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨matched_zero rfl (by decide), _, matched_big rfl (by decide +kernel), fun _ => in_range⟩
    | exact ⟨own_zero rfl (by norm_num), _, own_big rfl, fun h => absurd h (by decide)⟩
end Refine.RimeWider
