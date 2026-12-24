import Common.Tools.RingRot
import Common.Dist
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
theorem size_eq_zero {v : Fin n → ℤ} : size v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun i => Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h ▸ natAbs_le_size v i)), fun h => h ▸ size_zero⟩
theorem size_add_le (u v : Fin n → ℤ) : size (u + v) ≤ size u + size v := size_le_iff.2 fun i =>
  (Int.natAbs_add_le _ _).trans (add_le_add (natAbs_le_size u i) (natAbs_le_size v i))
theorem size_neg_eq (u : Fin n → ℤ) : size (-u) = size u := by simp only [size, Pi.neg_apply, Int.natAbs_neg]
theorem size_sub_le (u v : Fin n → ℤ) : size (u - v) ≤ size u + size v := by
  rw [sub_eq_add_neg, ← size_neg_eq v]; exact size_add_le ..
theorem size_sum_le {ι : Type} (s : Finset ι) (v : ι → Fin n → ℤ) : size (∑ j ∈ s, v j) ≤ ∑ j ∈ s, size (v j) :=
  le_sum_of_subadditive size size_zero.le size_add_le s v
theorem size_smul (x : ℤ) (v : Fin n → ℤ) : size (x • v) ≤ x.natAbs * size v := size_le_iff.2 fun i => by
  rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (natAbs_le_size v i)

/-! ## Products -/
theorem abs_ringMul_le {a : Fin 256 → ℤ} {v : Vec n ℤ} {x y : ℤ} (ha : ∀ k, |a k| ≤ x) (hv : ∀ i, |v i| ≤ y) (j : Fin n)
    (k : Fin 256) : |ringMul a v j k| ≤ 256 * (x * y) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (x * y) fun e _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  refine mul_le_mul ?_ (hv _) (abs_nonneg _) ((abs_nonneg _).trans (ha 0))
  split_ifs
  · exact ha _
  · rw [abs_neg]; exact ha _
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

theorem size_centred_le (v : Vec n Fq) : size (centred v) ≤ q / 2 := size_le_iff.2 fun i => ZMod.natAbs_valMinAbs_le (v i)
/-- Reduction modulo `q` and centring do not raise the norm. -/
theorem size_centred_modq (w : Vec n ℤ) : size (centred (modq w)) ≤ size w :=
  size_le_iff.2 fun i => size_le_of_int rfl (natAbs_le_size w i)
theorem centred_zero : centred (0 : Vec n Fq) = 0 := by funext i; simp [centred]
theorem centred_eq_zero {v : Vec n Fq} : centred v = 0 ↔ v = 0 :=
  ⟨fun h => by rw [← modq_centred v, h, modq_zero], fun h => h ▸ centred_zero⟩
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
theorem size_centred_sum {ι : Type} (s : Finset ι) (v : ι → Vec n Fq) :
    size (centred (∑ j ∈ s, v j)) ≤ ∑ j ∈ s, size (centred (v j)) :=
  le_sum_of_subadditive (fun v : Vec n Fq => size (centred v)) (by simp [centred_zero, size_zero]) size_add s v
theorem size_centred_scale {c : Fin 256 → ℤ} {w : ℕ} (hc : ∑ k, |c k| ≤ w) (v : Vec n Fq) :
    size (centred (scale c v)) ≤ w * size (centred v) := by
  conv_lhs => rw [← modq_centred v, ← modq_scale]
  exact (size_centred_modq _).trans (size_scale_le hc _)
theorem box_short (n w : ℕ) (v : Vec n Fq) (hv : v ∈ (box n w).support) : size (centred v) ≤ w := by
  rw [box, PMF.monad_map_eq_map, PMF.support_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  rw [size_le_iff]
  intro i
  have hx := (x i).isLt
  refine size_le_of_int (e := ((x i).val : ℤ) - w) (by push_cast; ring) ?_
  omega

theorem boxInt_range {lo : ℤ} {w : ℕ} {v : Vec n ℤ} (hv : v ∈ (boxInt n lo w).support) (i) : lo ≤ v i ∧ v i ≤ lo + w := by
  rw [boxInt, PMF.monad_map_eq_map, PMF.support_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  have hx := (x i).isLt
  constructor <;> simp only <;> omega
/-- A key of ML-DSA-65 has no coefficient above 4 in size. -/
theorem Stock.key_short {s : Pair} (hs : s ∈ Stock.key.support) : size s.1 ≤ 4 ∧ size s.2 ≤ 4 := by
  simp only [Stock.key, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨a, ha, c, hc, rfl⟩ := hs
  exact ⟨size_le_iff.2 fun i => by have := boxInt_range ha i; simp only; omega,
    size_le_iff.2 fun i => by have := boxInt_range hc i; simp only; omega⟩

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
theorem square_le_size (v : Fin m → ℤ) : square v ≤ m * size v ^ 2 :=
  (sum_le_card_nsmul _ _ (size v ^ 2) fun i _ => Nat.pow_le_pow_left (natAbs_le_size v i) 2).trans_eq (by simp)
theorem size_sq_le_square (v : Fin m → ℤ) : size v ^ 2 ≤ square v := by
  have : size v ≤ Nat.sqrt (square v) := size_le_iff.2 fun i => Nat.le_sqrt'.2
    (single_le_sum (f := fun i => (v i).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact Nat.le_sqrt'.1 this
theorem square_neg (v : Fin m → ℤ) : square (-v) = square v := by simp [square]
theorem square_rot (g : ZMod 512) (v : Vec n ℤ) : square (rot g v) = square v :=
  Fintype.sum_equiv (shiftE g n) _ _ fun i => by rw [rot_apply]; split_ifs <;> simp
end Common
