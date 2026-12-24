import Ml87.Glaze.Centred.Game.Statement.Protocol
import Ml87.Glaze.Centred.JointTest.Proof.Trim
-- A copy of `Glaze.Centred.Game.Proof.Honest.Trim` at the constants of ML-DSA-87.
/-! # The honest run: cells of 10 bits, and blocks that are padded -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.KeyOnly JointTest
open Finset hiding image
variable {t : Bool} {Γ : Setting} {α : Type} {n : ℕ}

theorem trim_sum {ι : Type} (s : Finset ι) {x : ι → Pad 11} (h : ∀ i ∈ s, trim t (x i) = x i) : trim t (∑ i ∈ s, x i) = ∑ i ∈ s, x i :=
  sum_induction x (fun v => trim t v = v) (fun a b ha hb => by rw [← ha, Proof.trim_trim_add, hb]) (Proof.trim_zero t) h
theorem sum_trim_ite {ι : Type} (s : Finset ι) {_ : ∀ i, Decidable (i ∈ s)} (x : ι → Pad 11) :
    ∑ i ∈ s, trim t (if i ∈ s then x i else 0) = ∑ i ∈ s, trim t (x i) := sum_congr rfl fun _ h => by rw [if_pos h]
@[simp] theorem padWith_coe (d : α) (f : Fin n → α) (k : Fin n) : padWith d f k = f k := dif_pos k.2
theorem read_coe (B : Order Γ) (x : Block Γ (Pad 11)) (k : Fin B.K) : B.read x k = trim B.rules.ten (x k) := padWith_coe ..
theorem number_lt {B : Order Γ} {b : ℕ} (hb : b < B.blocks) (k : Fin B.K) : B.number b k < B.size :=
  lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)

end Glaze.Game.Run
