import Gyre.Async.Proof.Arith.Base1
open Common

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

namespace Carry

def ind (p : Prop) : ℕ := if p then 1 else 0

theorem ind_eq (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  unfold ind
  congr

theorem two_bits (f : Fin (6 * 256) → ℕ → Prop) (b b' : Vec 6 Fq) (c : Fin (6 * 256)) {x y : ℕ} (hx : x < 2)
    (hy : y < 2) (hb : b c = x) (hb' : b' c = y) : two f b b' (b * b') c = ind (f c (2 * x + y)) := by
  simp only [two, Fin.sum_univ_four, Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, hb, hb']
  interval_cases x <;> interval_cases y <;> simp [ind]

def bor (x y z : ℕ) : ℕ := if x < y + z then 1 else 0

def last (u s w : ℕ) : ℕ := bor (u / 2 ^ 3 % 2) (s / 2 ^ 3 % 2) (bor (u / 2 ^ 2 % 2) (s / 2 ^ 2 % 2)
  (bor (u / 2 ^ 1 % 2) (s / 2 ^ 1 % 2) (bor (u / 2 ^ 0 % 2) (s / 2 ^ 0 % 2) (1 - w))))

theorem last_spec : ∀ u < 16, ∀ s < 16, ∀ w < 2,
    s + 1 ≤ u + w + 16 * last u s w ∧ u + w + 16 * last u s w < s + 17 := by
  decide +kernel

theorem last_mod (u r w : ℕ) : last u (r % 16) w = last u r w := by
  unfold last
  rw [show r % 16 / 2 ^ 3 % 2 = r / 2 ^ 3 % 2 by omega, show r % 16 / 2 ^ 2 % 2 = r / 2 ^ 2 % 2 by omega,
    show r % 16 / 2 ^ 1 % 2 = r / 2 ^ 1 % 2 by omega, show r % 16 / 2 ^ 0 % 2 = r / 2 ^ 0 % 2 by omega]

theorem borrows {u w : ℕ} (r : ℕ) (hu : u < 16) (hw : w < 2) :
    ∃ e < 16, e + r % 16 + 1 = u + w + 16 * last u r w := by
  have h := last_spec u hu (r % 16) (Nat.mod_lt _ (by norm_num)) w hw
  rw [last_mod] at h
  exact ⟨u + w + 16 * last u r w - r % 16 - 1, by omega, by omega⟩

end Carry

end Gyre.Async.Arith
