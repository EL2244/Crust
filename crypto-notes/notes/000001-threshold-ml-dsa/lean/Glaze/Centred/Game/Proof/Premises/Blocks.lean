import Glaze.Centred.Game.Statement.Protocol
import Glaze.Centred.JointTest.Proof.Trim
/-! # Blocks: values beyond the length, numbers of attempts, and the cells that a step reads -/
namespace Glaze.Game
open Common JointTest JointTest.Proof
section
variable {α β : Type} {n : ℕ} (d : α) (f : Fin n → α)
theorem padWith_fin (k : Fin n) : padWith d f k = f k := dif_pos k.2
theorem padWith_lt {k : ℕ} (h : k < n) : padWith d f k = f ⟨k, h⟩ := dif_pos h
theorem padWith_ge {k : ℕ} (h : n ≤ k) : padWith d f k = d := dif_neg h.not_gt
theorem padWith_map (g : α → β) (k : ℕ) : g (padWith d f k) = padWith (g d) (fun i => g (f i)) k := by
  unfold padWith; split_ifs <;> rfl
theorem padWith_injective : Function.Injective (padWith d : (Fin n → α) → ℕ → α) := fun f g h =>
  funext fun k => by rw [← padWith_fin d f, h, padWith_fin]
/-- A value that is not the default lies within the length. -/
theorem lt_of_padWith_ne {k : ℕ} (h : padWith d f k ≠ d) : k < n := not_le.1 fun l => h (padWith_ge d f l)
end

namespace Order
variable {Γ : Setting} (B : Order Γ) {b b' k k' : ℕ}
theorem number_lt (hb : b < B.blocks) (hk : k < B.K) : B.number b k < B.size :=
  (Nat.add_lt_add_left hk _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)
theorem number_div (hk : k < B.K) : B.number b k / B.K = b := by
  rw [number, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hk), Nat.div_eq_of_lt hk, Nat.zero_add]
theorem number_mod (hk : k < B.K) : B.number b k % B.K = k := by rw [number, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
theorem number_inj (hk : k < B.K) (hk' : k' < B.K) (h : B.number b k = B.number b' k') : b = b' ∧ k = k' :=
  ⟨by rw [← B.number_div (b := b) hk, h, B.number_div hk'], by rw [← B.number_mod (b := b) hk, h, B.number_mod hk']⟩
theorem number_fin_inj {k k' : Fin B.K} (h : B.number b k = B.number b' k') : b = b' ∧ k = k' :=
  (B.number_inj k.2 k'.2 h).imp_right Fin.ext
theorem read_fin (x : Block Γ (Pad 11)) (k : Fin B.K) : B.read x k = trim B.rules.ten (x k) := padWith_fin ..
theorem read_read (x : Block Γ (Pad 11)) : B.read (B.read x) = B.read x :=
  congrArg (padWith 0) (funext fun k => by rw [read_fin, trim_trim])
theorem trim_read (x : Block Γ (Pad 11)) (k : ℕ) : trim B.rules.ten (B.read x k) = B.read x k := by
  rw [read, padWith_map 0 _ (trim _), trim_zero]; simp only [trim_trim]
theorem read_padWith (f : Fin B.K → Pad 11) : B.read (padWith 0 f) = padWith 0 fun k => trim B.rules.ten (f k) :=
  congrArg (padWith 0) (funext fun k => by rw [padWith_fin])
end Order
end Glaze.Game
