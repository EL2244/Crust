import Glaze.Samples.Proof.Slope
import Glaze.Lasting.Witness.Primes

/-! # Linear claims

On straight places the two sums differ by the joined digit times the error plus a constant, and the joined digit runs one
to one over `2^220` consecutive integers. -/

noncomputable section

namespace Glaze.Samples

open Finset
open scoped Classical

/-- A list of digits as a number in base 2,048. -/
def number {n : ℕ} (Δ : Fin n → Digit) : ℕ := finFunctionFinEquiv Δ

theorem number_lt {n : ℕ} (Δ : Fin n → Digit) : number Δ < 2048 ^ n := (finFunctionFinEquiv Δ).2

theorem number_injective {n : ℕ} : Function.Injective (number (n := n)) := fun _ _ h =>
  finFunctionFinEquiv.injective (Fin.ext h)

/-- A sum of digits with the factors `2^(11 c)` is the number less a constant. -/
theorem sum_dig {n q : ℕ} (Δ : Fin n → Digit) :
    ∑ c, (2 : ZMod q) ^ (11 * c.val) * dig (Δ c) = number Δ - ∑ c : Fin n, 2 ^ (11 * c.val) * 1024 := by
  rw [number, finFunctionFinEquiv_apply, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [dig, pow_mul]
  push_cast
  norm_num
  ring

theorem eq_of_div_of_cast {q x y : ℕ} (h : (x : ZMod q) = y) (e : x / q = y / q) : x = y := by
  rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, (ZMod.natCast_eq_natCast_iff' _ _ _).1 h, e]

theorem Place.Line.exists_const {p : ℕ} {ι : Type} {a : ι → Place p} {θ : ι → Column → ℝ} {G : Column → Finset Digit}
    {w : ι → ZMod p} (h : ∀ v c, (a v).Line (θ v c) (w v) (G c)) :
    ∃ k : ι → Column → ZMod p, ∀ Δ ∈ Fintype.piFinset G, ∀ v c, (a v).key (θ v c) (Δ c) = w v * dig (Δ c) + k v c := by
  choose k hk using h
  exact ⟨k, fun Δ hΔ v c => by rw [← hk v c _ (Fintype.mem_piFinset.1 hΔ c)]; ring⟩

theorem joinQ_line (w : ZMod Q) (x k : Column → ZMod Q) : joinQ (fun c => w * x c + k c) = w * joinQ x + joinQ k := by
  simp only [joinQ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by ring

theorem linearClaim : LinearClaim := by
  intro V a θ G w γ ρ y h ne
  have : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩
  obtain ⟨k, hk⟩ := Place.Line.exists_const fun v => (h v).2
  rw [show 2 ^ 88 + 1 = (range (2048 ^ 20 / Q + 1)).card by rw [card_range]; norm_num [Q]]
  refine card_le_card_of_injOn (fun Δ => number Δ / Q) (fun Δ _ => mem_coe.2 (mem_range.2
    (Nat.lt_succ_of_le (Nat.div_le_div_right (number_lt Δ).le)))) fun Δ hΔ Δ' hΔ' e => number_injective ?_
  obtain ⟨m, e1⟩ := mem_filter.1 hΔ
  obtain ⟨m', e2⟩ := mem_filter.1 hΔ'
  simp only [hk Δ m, joinQ_line, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul] at e1
  simp only [hk Δ' m', joinQ_line, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul] at e2
  have : joinQ (fun c => dig (Δ c)) = joinQ fun c => dig (Δ' c) :=
    mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e1 - e2)
  rw [joinQ, joinQ, sum_dig, sum_dig, sub_left_inj] at this
  exact eq_of_div_of_cast this e

end Glaze.Samples

end
