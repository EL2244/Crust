import Ml87.Glaze.Common.Tools.Ring
import Ml87.Common.Dist
-- A copy of `Common.Tools.Norm`, cut to what is used here, with no constant changed.
/-! # The infinity norm, centred representatives and the squared Euclidean norm -/
noncomputable section
namespace Common
open Classical Finset Function Negacyclic
variable {n m : ℕ}

/-! ## The infinity norm of integer vectors -/
theorem size_le_iff {v : Fin n → ℤ} {B : ℕ} : size v ≤ B ↔ ∀ i, (v i).natAbs ≤ B := by
  simp [size]
theorem size_le_iff_abs {v : Fin n → ℤ} {b : ℕ} : size v ≤ b ↔ ∀ i, |v i| ≤ b := by
  simp only [size, Finset.sup_le_iff, mem_univ, true_imp_iff, Int.abs_eq_natAbs, Nat.cast_le]
theorem size_lt_iff {v : Fin n → ℤ} {B : ℕ} (hB : 0 < B) : size v < B ↔ ∀ i, (v i).natAbs < B := by
  simp [size, Finset.sup_lt_iff (show (⊥ : ℕ) < B from hB)]
theorem natAbs_le_size (v : Fin n → ℤ) (i : Fin n) : (v i).natAbs ≤ size v :=
  le_sup (f := fun i => (v i).natAbs) (mem_univ i)
theorem abs_le_size (v : Fin n → ℤ) (i : Fin n) : |v i| ≤ size v := size_le_iff_abs.1 le_rfl i
theorem size_zero : size (0 : Fin n → ℤ) = 0 := Nat.le_zero.1 (size_le_iff.2 fun _ => le_rfl)
theorem size_add_le (u v : Fin n → ℤ) : size (u + v) ≤ size u + size v := size_le_iff.2 fun i =>
  (Int.natAbs_add_le _ _).trans (add_le_add (natAbs_le_size u i) (natAbs_le_size v i))
/-! ## Products -/
/-- Each coefficient of `c v` is at most the 1-norm of `c` times the largest size in `v`. -/
theorem abs_scale_le (c : Fin 256 → ℤ) (v : Vec n ℤ) (y : ℤ) (h : ∀ i, |v i| ≤ y) (i) :
    |scale c v i| ≤ (∑ k, |c k|) * y := by
  unfold scale ringMul
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun e => |c (i.modNat - e)| * y) fun e _ => ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (by split_ifs <;> simp) (h _) (abs_nonneg _) (abs_nonneg _)
  · rw [← sum_mul, Fintype.sum_equiv (Equiv.subLeft i.modNat) (fun e => |c (i.modNat - e)|) (fun k => |c k|) fun _ => rfl]
theorem size_scale_le {c : Fin 256 → ℤ} {w : ℕ} (hc : ∑ k, |c k| ≤ w) (v : Vec n ℤ) : size (scale c v) ≤ w * size v :=
  size_le_iff_abs.2 fun i => (abs_scale_le c v _ (abs_le_size v) i).trans (by push_cast; gcongr)

/-! ## Centred representatives modulo q -/
theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
/-- An integer bounds the centred size of its class. -/
theorem size_le_of_int {x : Fq} {e : ℤ} {B : ℕ} (hx : x = (e : Fq)) (he : e.natAbs ≤ B) :
    x.valMinAbs.natAbs ≤ B :=
  (ZMod.natAbs_min_of_le_div_two q _ _ (by simp [hx]) (ZMod.natAbs_valMinAbs_le x)).trans he

/-- Centring undoes the reduction of an integer vector that lies within `q/2`. -/
theorem centred_modq (w : Vec n ℤ) (h : size w ≤ q / 2) : centred (modq w) = w := by
  funext i
  have hi : (w i).natAbs ≤ q / 2 := le_trans (Finset.le_sup (f := fun i => (w i).natAbs) (Finset.mem_univ i)) h
  simp only [centred, modq]
  rw [ZMod.valMinAbs_spec]
  have hq : (q : ℤ) = 8380417 := by norm_num [q]
  have hq2 : q / 2 = 4190208 := by norm_num [q]
  rw [hq2] at hi
  refine ⟨rfl, ?_, ?_⟩ <;> rcases Int.natAbs_eq (w i) with h | h <;> push_cast [hq] <;> omega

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
theorem size_centred_scale {c : Fin 256 → ℤ} {w : ℕ} (hc : ∑ k, |c k| ≤ w) (v : Vec n Fq) :
    size (centred (scale c v)) ≤ w * size (centred v) := by
  conv_lhs => rw [← modq_centred v, ← modq_scale]
  exact (size_centred_modq _).trans (size_scale_le hc _)
/-! ## The squared Euclidean norm -/
/-- The squared Euclidean norm of an integer vector. -/
def square (v : Fin n → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2
/-- Element `i` of an integer vector. -/
def part (v : Vec n ℤ) (i : Fin n) (k : Fin 256) : ℤ := v (finProdFinEquiv (i, k))
theorem square_cast (v : Fin m → ℤ) : (square v : ℝ) = ∑ i, (v i : ℝ) ^ 2 := by
  simp [square]
theorem square_int (v : Fin m → ℤ) : (square v : ℤ) = ∑ i, v i ^ 2 := by
  simp [square]
theorem square_parts (v : Vec n ℤ) : square v = ∑ p, square (part v p) := by
  simp only [square, part]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
end Common
