import Ml87.Common.Tools.RingRot
import Ml87.Common.Dist
-- A copy of `Common.Tools.Norm` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The infinity norm and centred representatives -/
noncomputable section
namespace Common
open Classical Finset Function Negacyclic
variable {n m : ℕ}

/-! ## The infinity norm of integer vectors -/
theorem size_le_iff {v : Fin n → ℤ} {B : ℕ} : size v ≤ B ↔ ∀ i, (v i).natAbs ≤ B := by
  simp [size]
theorem size_lt_iff {v : Fin n → ℤ} {B : ℕ} (hB : 0 < B) : size v < B ↔ ∀ i, (v i).natAbs < B := by
  simp [size, Finset.sup_lt_iff (show (⊥ : ℕ) < B from hB)]
theorem natAbs_le_size (v : Fin n → ℤ) (i : Fin n) : (v i).natAbs ≤ size v :=
  le_sup (f := fun i => (v i).natAbs) (mem_univ i)
/-! ## Centred representatives modulo q -/
theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
/-- An integer bounds the centred size of its class. -/
theorem size_le_of_int {x : Fq} {e : ℤ} {B : ℕ} (hx : x = (e : Fq)) (he : e.natAbs ≤ B) :
    x.valMinAbs.natAbs ≤ B :=
  (ZMod.natAbs_min_of_le_div_two q _ _ (by simp [hx]) (ZMod.natAbs_valMinAbs_le x)).trans he

/-- Reduction modulo `q` and centring do not raise the norm. -/
theorem size_centred_modq (w : Vec n ℤ) : size (centred (modq w)) ≤ size w :=
  size_le_iff.2 fun i => size_le_of_int rfl (natAbs_le_size w i)
theorem centred_zero : centred (0 : Vec n Fq) = 0 := by funext i; simp [centred]
theorem size_add (u v : Vec n Fq) : size (centred (u + v)) ≤ size (centred u) + size (centred v) := by
  rw [size_le_iff]
  intro i
  have h1 := (ZMod.natAbs_valMinAbs_add_le (u i) (v i)).trans (Int.natAbs_add_le _ _)
  have h2 : (centred u i).natAbs ≤ size (centred u) := le_sup (f := fun i => (centred u i).natAbs) (mem_univ i)
  have h3 : (centred v i).natAbs ≤ size (centred v) := le_sup (f := fun i => (centred v i).natAbs) (mem_univ i)
  simp only [centred, Pi.add_apply] at h1 h2 h3 ⊢
  omega

theorem size_neg (u : Vec n Fq) : size (centred (-u)) = size (centred u) := by
  simp only [size, centred, Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]

theorem size_sub (u v : Vec n Fq) : size (centred (u - v)) ≤ size (centred u) + size (centred v) := by
  rw [sub_eq_add_neg, ← size_neg v]; exact size_add ..
theorem boxInt_range {lo : ℤ} {w : ℕ} {v : Vec n ℤ} (hv : v ∈ (boxInt n lo w).support) (i) : lo ≤ v i ∧ v i ≤ lo + w := by
  rw [boxInt, PMF.monad_map_eq_map, PMF.support_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  have hx := (x i).isLt
  constructor <;> simp only <;> omega
end Common
