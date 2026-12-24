import ExactSeeds.Prep.Proof.WiredAdd
import ExactSeeds.Prep.Statement.WiringSort
/-! # Linear steps on written rows -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ m : ℕ}
variable {a : Row V A} {x : W.Ω → ℕ → Bit} {m' : ℕ}
theorem flat_unit : Flat W τ m unit fun _ => Sorter.unit := fun _ => .cond (fun _ => .one) fun _ => .zero
theorem Flat.upto (h : Flat W τ m a x) (r : ℕ) : Holds W τ ((r + 1) * m) (upto a r) fun ω => Sorter.upto (x ω) r :=
  (Holds.sum (range (r + 1)) fun k _ => h k).le (by simp)
theorem Flat.above (h : Flat W τ m a x) (cap r : ℕ) : Holds W τ ((cap - r) * m) (above cap a r) fun ω => Sorter.above cap (x ω) r :=
  (Holds.sum (Ioc r cap) fun k _ => h k).le (by simp)
theorem Flat.fill {ν : Wire V A} {y : W.Ω → Bit} {n : ℕ} (hν : Holds W τ m' ν y) (h : ∀ r, 1 ≤ r → r < n → Holds W τ m (a r) (x · r)) :
    Flat W τ (m' + (n - 1) * m) (fill ν n a) fun ω => Sorter.fill (y ω) n (x ω) := fun r =>
  .cond (fun _ => by simpa using hν.add (Holds.sum (Ico 1 n) fun s hs => h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2)) fun e =>
    .cond (fun b => (h r (by omega) b).le ⟨le_rfl, (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_left ..)⟩) fun _ => .zero
end ExactSeeds.Prep.Wiring
