import Complete.Binom
/-! The closed form of the lower tail, and checks on grids. -/
namespace MlDsa.Complete
open Skel

/-- x choose i. -/
def bin (x : Rat) : Nat → Rat
  | 0 => 1
  | i + 1 => bin x i * (x - i) / (i + 1)
theorem succ_ne (i : Nat) : (i : Rat) + 1 ≠ 0 := by have : (0 : Rat) ≤ i := Rat.natCast_nonneg; grind
theorem bin_up (x : Rat) : ∀ i, bin (x + 1) (i + 1) = bin x i * (x + 1) / (i + 1)
  | 0 => by simp [bin]; grind
  | i + 1 => by
    have a := succ_ne i
    have b := succ_ne (i + 1)
    rw [bin, bin_up x i, bin]; simp only [Rat.natCast_add] at *; grind
theorem pascal (x : Rat) (i : Nat) : bin (x + 1) (i + 1) = bin x (i + 1) + bin x i := by
  have a := succ_ne i
  rw [bin_up, bin]; grind
theorem bin_zero : ∀ i, bin 0 (i + 1) = 0
  | 0 => by simp [bin]; grind
  | i + 1 => by rw [bin, bin_zero i]; grind
/-- The sum of (x choose i) r^i over i < k. -/
def part (r x : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => part r x k + bin x k * r ^ k
theorem part_zero (r : Rat) : ∀ k, part r 0 (k + 1) = 1
  | 0 => by simp [part, bin, Rat.pow_zero]
  | k + 1 => by rw [part, part_zero r k, bin_zero]; grind
theorem part_up (r x : Rat) : ∀ k, part r (x + 1) (k + 1) = part r x (k + 1) + r * part r x k
  | 0 => by simp [part, bin]
  | k + 1 => by rw [part, part_up r x k, pascal, part, part, part, Rat.pow_succ]; grind
theorem below_eq {e r : Rat} (h : e = (1 - e) * r) : ∀ k n, below e k n = (1 - e) ^ n * part r n k
  | 0, _ => by simp [below, part]
  | k + 1, 0 => by rw [below, show ((0 : Nat) : Rat) = 0 from rfl, part_zero]; simp [Rat.pow_zero]
  | k + 1, n + 1 => by
    rw [below, below_eq h (k + 1) n, below_eq h k n, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, part_up, Rat.pow_succ]
    generalize (1 - e) ^ n = p
    generalize part r n (k + 1) = a
    generalize part r n k = b
    have : e * (p * b) = (1 - e) * r * (p * b) := by rw [← h]
    grind
/-- The same sum by Horner's rule, from the term i on, and a lower bound in units of 1 / S for r = 1 / R. -/
def horner (r x : Rat) : Nat → Nat → Rat
  | 0, _ => 0
  | k + 1, i => 1 + (x - i) / (i + 1) * r * horner r x k (i + 1)
theorem horner_eq (r x : Rat) : ∀ k i, part r x (i + k) = part r x i + bin x i * r ^ i * horner r x k i
  | 0, _ => by simp [horner]
  | k + 1, i => by
    rw [show i + (k + 1) = i + 1 + k by omega, horner_eq r x k (i + 1), part, bin, Rat.pow_succ, horner]; grind
def floors (R S n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => S + (n - i) * floors R S n k (i + 1) / ((i + 1) * R)
theorem floors_le {R S n : Nat} (hR : 0 < R) : ∀ k i, i + k ≤ n → (floors R S n k i : Rat) ≤ S * horner (R : Rat)⁻¹ n k i
  | 0, _, _ => by simp [floors, horner]
  | k + 1, i, h => by
    have ih := floors_le (S := S) (n := n) hR k (i + 1) (by omega)
    have a := succ_ne i
    have p : (0 : Rat) < ((i + 1) * R : Nat) := Rat.natCast_pos.2 (Nat.mul_pos (Nat.succ_pos i) hR)
    have d := Rat.natCast_le_natCast.2 (Nat.div_mul_le_self ((n - i) * floors R S n k (i + 1)) ((i + 1) * R))
    have m := Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a := n - i))
    have s : ((n - i : Nat) : Rat) = n - i := by
      have := congrArg (fun x : Nat => (x : Rat)) (show n - i + i = n by omega)
      simp only [Rat.natCast_add] at this; grind
    have r : (R : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 hR)
    rw [floors, horner, Rat.natCast_add]
    rw [Rat.natCast_mul, Rat.natCast_mul (n - i)] at d
    generalize (((n - i) * floors R S n k (i + 1) / ((i + 1) * R) : Nat) : Rat) = y at d ⊢
    have z := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans d m) (Rat.le_of_lt (Rat.inv_pos.2 p))
    rw [Rat.mul_assoc y, Rat.mul_inv_cancel _ (Rat.ne_of_gt p), s, Rat.natCast_mul, Rat.natCast_add] at z
    generalize horner _ _ _ _ = H at z ⊢
    have : (n - i : Rat) * (S * H) * (((i : Rat) + ((1 : Nat) : Rat)) * (R : Rat))⁻¹ = S * ((n - i) / (i + 1) * (R : Rat)⁻¹ * H) := by
      rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
    grind

/-- The check at the multiple j + 1 of g. -/
def under (ρ a c : Rat) (R S k n₀ g j : Nat) : Bool :=
  decide (n₀ < g * (j + 1) → (a - c * (g * j - n₀ : Nat)) * S ≤ ρ ^ (j + 1) * floors R S (g * (j + 1)) k 0)
theorem all_join {p : Nat → Bool} {m n : Nat} (h : (List.range m).all p = true) (h' : (List.range' m n).all p = true) :
    (List.range (m + n)).all p = true := by
  rw [List.range_eq_range'] at h ⊢
  rw [← List.range'_append_1, List.all_append, h, Nat.zero_add, h']; rfl

variable {e : Rat} (h0 : 0 ≤ e) (h1 : e ≤ 1)
include h0 h1
/-- A line below the tail, checked at the multiples of g. -/
theorem line_of {ρ a c : Rat} {R S k n₀ g J : Nat} (hR : 0 < R ∧ 0 < S ∧ k ≤ n₀) (h : e = (1 - e) * (R : Rat)⁻¹) (hg : 0 < g) (hc : 0 ≤ c)
    (hρ : 0 ≤ ρ ∧ ρ ≤ (1 - e) ^ g) (hJ : a - c * (g * J - n₀ : Nat) ≤ 0)
    (all : (List.range J).all (under ρ a c R S k n₀ g) = true) (v : Nat) :
    a - c * v ≤ below e k (n₀ + v) := by
  have d := Nat.div_add_mod (n₀ + v) g
  have m := Nat.mod_lt (n₀ + v) hg
  have lo : ∀ j, g * j ≤ n₀ + v → a - c * v ≤ a - c * (g * j - n₀ : Nat) := fun j hj => by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (show g * j - n₀ ≤ v by omega)) hc
    grind
  by_cases b : (n₀ + v) / g < J
  · have n : n₀ + v < g * ((n₀ + v) / g + 1) := by rw [Nat.mul_succ]; omega
    have x := of_decide_eq_true (List.all_eq_true.1 all _ (List.mem_range.2 b)) (by omega)
    refine Rat.le_trans (lo ((n₀ + v) / g) (by omega)) (Rat.le_trans ?_ (below_anti h0 h1 k (Nat.le_of_lt n)))
    have y := horner_eq (R : Rat)⁻¹ (g * ((n₀ + v) / g + 1) : Nat) k 0
    rw [show ∀ x r, bin x 0 * r ^ 0 = 1 from fun _ _ => by simp [bin, Rat.pow_zero], show ∀ r x, part r x 0 = 0 from fun _ _ => rfl,
      Nat.zero_add, Rat.zero_add, Rat.one_mul] at y
    have f := floors_le (S := S) (n := g * ((n₀ + v) / g + 1)) hR.1 k 0 (by omega)
    have w := mul_le_mul' (pow_le_pow_left hρ.1 hρ.2 ((n₀ + v) / g + 1)) f (Rat.pow_nonneg hρ.1) Rat.natCast_nonneg
    rw [below_eq h, y, pow_mul']
    refine Rat.le_of_mul_le_mul_right (Rat.le_trans x (Rat.le_trans w (le_of_eq' ?_))) (Rat.natCast_pos.2 hR.2.1)
    grind
  · exact Rat.le_trans (lo J (Nat.le_trans (Nat.mul_le_mul_left g (Nat.le_of_not_lt b)) (by omega)))
      (Rat.le_trans hJ (below_nonneg h0 h1 _ _))
theorem pow_anti {m n : Nat} (h : m ≤ n) : (1 - e) ^ n ≤ (1 - e) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have a : (1 - e) ^ k ≤ 1 := by have := pow_le_pow_left (a := 1 - e) (b := 1) (by grind) (by grind) k; rwa [one_pow'] at this
  have := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (n := m) (show 0 ≤ 1 - e by grind))
  rw [pow_add']; grind
/-- Rising weights w, checked at a + s i, with 1 - e = p / E and (1 - e)^g ≤ R / S. -/
theorem weights_of {p E R S g a s D β J : Nat} {w : Nat → Nat} (hw : ∀ x y, x ≤ y → w x ≤ w y) (hs : 0 < s ∧ 0 < E ∧ 0 < S) (hp : (1 - e) * E = p) (hρ : (1 - e) ^ g * S ≤ R)
    (all : (List.range J).all (fun i => let n := w (a + s * i)
      decide (R ^ (n / g) * p ^ (n % g) * D ≤ (D - (a + s * i + (s - 1) - β)) * (S ^ (n / g) * E ^ (n % g)))) = true) (x : Nat) (hx : a ≤ x ∧ x < a + s * J) :
    (1 - e) ^ w x * (D : Nat) ≤ ((D - (x - β) : Nat) : Rat) := by
  have d := Nat.div_add_mod (x - a) s
  have m := Nat.mod_lt (x - a) hs.1
  have y := of_decide_eq_true (List.all_eq_true.1 all ((x - a) / s) (List.mem_range.2 (Nat.div_lt_of_lt_mul (by omega))))
  have z := hw (a + s * ((x - a) / s)) x (by omega)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (pow_anti h0 h1 z) Rat.natCast_nonneg) (Rat.le_trans ?_
    (Rat.natCast_le_natCast.2 (show D - (a + s * ((x - a) / s) + (s - 1) - β) ≤ _ by omega)))
  generalize w (a + s * ((x - a) / s)) = n at y ⊢
  have q : 0 ≤ 1 - e := by grind
  have k := Rat.natCast_le_natCast.2 y
  have t : (0 : Rat) < (S ^ (n / g) * E ^ (n % g) : Nat) := Rat.natCast_pos.2 (Nat.mul_pos (Nat.pow_pos hs.2.2) (Nat.pow_pos hs.2.1))
  rw [Rat.natCast_mul (D - _)] at k
  refine Rat.le_of_mul_le_mul_right (Rat.le_trans ?_ k) t
  have a' := pow_le_pow_left (Rat.mul_nonneg (Rat.pow_nonneg q) Rat.natCast_nonneg) hρ (n / g)
  have b := Rat.mul_le_mul_of_nonneg_right a' (Rat.mul_nonneg (Rat.pow_nonneg (n := n % g) (Rat.natCast_nonneg (a := p))) (Rat.natCast_nonneg (a := D)))
  simp only [Rat.natCast_mul, Rat.natCast_pow]
  conv => lhs; rw [← Nat.div_add_mod n g, pow_add', pow_mul', Nat.div_add_mod]
  rw [mul_pow'] at b
  conv at b => lhs; rw [← hp, mul_pow']
  grind
end MlDsa.Complete
