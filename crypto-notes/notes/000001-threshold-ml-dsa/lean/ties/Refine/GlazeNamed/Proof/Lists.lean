import Refine.GlazeNamed.Statement.Forms
import Refine.GlazeProof.Proof.Abs
import Refine.GlazeProof.Proof.Sound
/-! # Tables and places, as lists and as typed values -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-! ## Tables -/
section
variable {α : Type} {m n : ℕ}
theorem flat_eq (x : Fin m → Fin n → α) : flat x = List.ofFn fun k : Fin (m * n) => x k.divNat k.modNat := by
  rw [List.ofFn_mul, flat]
  congr 2
  funext i
  congr 1
  funext j
  have := j.2
  congr 1 <;> apply Fin.ext
  · show _ = (i.val * n + j.val) / n
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add]
  · show _ = (i.val * n + j.val) % n
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
theorem flat_length (x : Fin m → Fin n → α) : (flat x).length = m * n := by simp [flat_eq]
end

/-! ## Places -/
theorem later_eq : laterPlaces = ((List.range 2336).filter fun n =>
    decide (1632 ≤ n ∧ n < 1691 ∨ 1696 ≤ n ∧ n < 2050 ∨ 2064 ≤ n ∧ n < 2322)).map fun n => (n / 16, n % 16) := by decide +kernel
theorem leaf_eq : leafPlaces = ((List.range 2336).filter fun n =>
    decide (n < 1088 ∧ n % 272 < 257 ∨ 1088 ≤ n ∧ n < 1095)).map fun n => (n / 16, n % 16) := by decide +kernel
theorem spot_of (c : Spot) : spot (16 * c.1.val + c.2.val) = c := by
  have h1 := c.1.2
  have h2 := c.2.2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (16 * c.1.val + c.2.val) / 16 % 146 = _
    omega
  · show (16 * c.1.val + c.2.val) % 16 = _
    omega
theorem mem_places {Q : ℕ → Prop} [DecidablePred Q] (p : Place) :
    p ∈ ((List.range 2336).filter fun n => decide (Q n)).map (fun n => (n / 16, n % 16)) ↔
      p.1 < 146 ∧ p.2 < 16 ∧ Q (16 * p.1 + p.2) := by
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
    exact ⟨by show n / 16 < 146; omega, Nat.mod_lt _ (by decide), by rwa [Nat.div_add_mod]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, ⟨by omega, h3⟩, Prod.ext (by show _ / 16 = _; omega) (by show _ % 16 = _; omega)⟩
theorem mem_leaf (c : Spot) : (c.1.val, c.2.val) ∈ leafPlaces ↔ IsLeaf c := by
  rw [leaf_eq, mem_places]; exact ⟨fun h => h.2.2, fun h => ⟨c.1.2, c.2.2, h⟩⟩
theorem lengths : leafPlaces.length = 1035 ∧ laterPlaces.length = 671 := by decide +kernel

end Refine.Glaze.Argument
