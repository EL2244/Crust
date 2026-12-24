import AllLive.Witness.SharpRate
/-! # The recurrence of the Hermite moments on integers, modulo a large number -/
namespace AllLive.Witness
open Finset MomentMatching
open MomentMatching.Proof.Hermite (He_zero He_one He_succ_succ)
open scoped Nat
set_option exponentiation.threshold 500

/-- `2000^k He_k(a / 2000)`. -/
def heZ (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | k + 2 => a * heZ a (k + 1) - (k + 1 : ℕ) * 4000000 * heZ a k
theorem heZ_cast (a : ℤ) : ∀ k, (heZ a k : ℝ) = He k (a / 2000) * 2000 ^ k
  | 0 => by simp [heZ, He_zero]
  | 1 => by simp [heZ, He_one]
  | k + 2 => by rw [heZ, He_succ_succ]; push_cast; rw [heZ_cast a (k + 1), heZ_cast a k]; ring
/-- A bound on its size for `|a| ≤ 20143`. -/
def heV : ℕ → ℕ
  | 0 => 1
  | 1 => 20143
  | k + 2 => 20143 * heV (k + 1) + (k + 1) * 4000000 * heV k
theorem heZ_le {a : ℤ} (h : |a| ≤ 20143) : ∀ k, |heZ a k| ≤ heV k
  | 0 => by simp [heZ, heV]
  | 1 => by simpa [heZ, heV] using h
  | k + 2 => by
    rw [heZ, heV]
    refine (abs_sub ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (a := ((k + 1 : ℕ) : ℤ) * 4000000) (by positivity)]; push_cast
    gcongr <;> [exact heZ_le h (k + 1); exact heZ_le h k]
def forceInt {α : Type} (x : ℤ) (k : ℤ → α) : α := match x with
  | .ofNat n => force n fun n => k (.ofNat n)
  | .negSucc n => force n fun n => k (.negSucc n)
theorem forceInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by cases x <;> simp [forceInt, force_eq]
theorem heV_mono : Monotone heV := monotone_nat_of_le_succ fun k => match k with
  | 0 => by decide
  | k + 1 => by rw [heV]; omega
/-- A sign, a size and two residues. -/
abbrev Lane := Bool × ℕ × ℕ × ℕ
def next (M c : ℕ) (x : Lane) : ℕ := Nat.mod (Nat.add (Nat.mul x.2.1 (cond x.1 (Nat.sub M x.2.2.2) x.2.2.2)) (Nat.mul c (Nat.sub M x.2.2.1))) M
/-- One step of the recurrence in each lane, modulo `M`, with the sum of the older residues. -/
def stepL {α : Type} (M c : ℕ) : List Lane → ℕ → (List Lane → ℕ → α) → α
  | [], s, k => k [] s
  | (b, a, x, y) :: l, s, k => force (next M c (b, a, x, y)) fun z => force (Nat.add s x) fun s' =>
    stepL M c l s' fun l' t => k ((b, a, y, z) :: l') t
theorem stepL_eq {α : Type} (M c : ℕ) (l : List Lane) (s : ℕ) (k : List Lane → ℕ → α) :
    stepL M c l s k = k (l.map fun x => (x.1, x.2.1, x.2.2.2, next M c x)) (s + (l.map (·.2.2.1)).sum) := by
  induction l generalizing s k with
  | nil => rfl
  | cons x l ih => obtain ⟨b, a, x, y⟩ := x; simp [stepL, force_eq, ih, add_assoc]
/-- Bounds on the sizes of the scaled moments, from a centre `c` and a radius `ρ`. -/
def runL (M w : ℕ) : ℕ → ℕ → List Lane → ℤ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _, _, _ => []
  | n + 1, k, l, c, ρ, V, V' => force ((k + 1) * 4000000) fun e => stepL M e l 0 fun l' s =>
    forceInt (143 * c + 40000 * Int.bmod s M) fun c' => force (143 * ρ + 40000 * (w * V)) fun ρ' =>
    force (20143 * V' + (k + 1) * 4000000 * V) fun V'' => (c'.natAbs + ρ') :: runL M w n (k + 1) l' c' ρ' V' V''
def residue (M : ℕ) (x : ℤ) : ℕ := (x % M).toNat
theorem residue_cast {M : ℕ} (h : 0 < M) (x : ℤ) : (residue M x : ℤ) = x % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
theorem residue_le {M : ℕ} (h : 0 < M) (x : ℤ) : residue M x ≤ M := by
  have := residue_cast h x; have := Int.emod_lt_of_pos x (b := M) (by omega); omega
def lanes (M : ℕ) (a w : ℕ → ℤ) (k : ℕ) : List Lane := (List.range 401).map fun j =>
  (decide (a j < 0), (a j).natAbs, residue M (w j * heZ (a j) k), residue M (w j * heZ (a j) (k + 1)))
theorem next_eq {M : ℕ} (h : 0 < M) (a x y : ℤ) (c : ℕ) :
    next M c (decide (a < 0), a.natAbs, residue M x, residue M y) = residue M (a * y - c * x) := by
  have hx := residue_le h x; have hy := residue_le h y
  refine Int.natCast_inj.1 ?_
  rw [residue_cast h]
  simp only [next, show ∀ u v, Nat.mod u v = u % v from fun _ _ => rfl, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  have mx : ((M - residue M x : ℕ) : ℤ) ≡ -x [ZMOD M] := by
    rw [Nat.cast_sub hx, residue_cast h]; simpa using (Int.modEq_zero_iff_dvd.2 dvd_rfl).sub (Int.mod_modEq x M)
  have my : ((M - residue M y : ℕ) : ℤ) ≡ -y [ZMOD M] := by
    rw [Nat.cast_sub hy, residue_cast h]; simpa using (Int.modEq_zero_iff_dvd.2 dvd_rfl).sub (Int.mod_modEq y M)
  have ry : (residue M y : ℤ) ≡ y [ZMOD M] := residue_cast h y ▸ Int.mod_modEq y M
  rw [Int.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, sub_eq_add_neg, ← mul_neg]
  refine Int.ModEq.add ?_ (mx.mul_left _)
  by_cases n : a < 0
  · simp only [n, decide_true, cond_true]; rw [Int.natCast_natAbs, abs_of_neg n]; simpa using my.mul_left (-a)
  · simp only [n, decide_false, cond_false]; rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.1 n)]; exact ry.mul_left a
theorem lanes_next {M : ℕ} (h : 0 < M) (a w : ℕ → ℤ) (k : ℕ) :
    (lanes M a w k).map (fun x => (x.1, x.2.1, x.2.2.2, next M ((k + 1) * 4000000) x)) = lanes M a w (k + 1) := by
  simp only [lanes, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, next_eq h, heZ]; congr 4; push_cast; ring
theorem lanes_sum {M : ℕ} (h : 0 < M) (a w : ℕ → ℤ) (k : ℕ) (small : 2 * |∑ j ∈ range 401, w j * heZ (a j) k| < M) :
    Int.bmod (0 + ((lanes M a w k).map (·.2.2.1)).sum : ℕ) M = ∑ j ∈ range 401, w j * heZ (a j) k := by
  have e : ((lanes M a w k).map (·.2.2.1)).sum = ∑ j ∈ range 401, residue M (w j * heZ (a j) k) := by rw [lanes, List.map_map]; rfl
  have m : ((∑ j ∈ range 401, residue M (w j * heZ (a j) k) : ℕ) : ℤ) % M = (∑ j ∈ range 401, w j * heZ (a j) k) % M := by
    push_cast; simp only [residue_cast h]; exact (Finset.sum_int_mod ..).symm
  obtain ⟨l, u⟩ := abs_lt.1 (show |∑ j ∈ range 401, w j * heZ (a j) k| < (M + 1) / 2 by omega)
  rw [zero_add, e, ← Int.emod_bmod, m, Int.emod_bmod, Int.bmod_eq_of_le (by omega) (by omega)]
theorem runL_bound {M : ℕ} (hM : 0 < M) {a w : ℕ → ℤ} {e N : ℕ} {x : ℕ → ℝ} (small : ∀ k < N, 2 * |∑ j ∈ range 401, w j * heZ (a j) k| < M)
    (step : ∀ k, |x (k + 1) - (143 * x k + 40000 * (∑ j ∈ range 401, w j * heZ (a j) k : ℤ))| ≤ 40000 * (e * heV k)) :
    ∀ n k (c : ℤ) (ρ : ℕ), k + n ≤ N → |x k - c| ≤ ρ → ∀ i < n,
      |x (k + 1 + i)| ≤ ((runL M e n k (lanes M a w k) c ρ (heV k) (heV (k + 1))).getD i 0 : ℕ)
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, k, c, ρ, hN, h, i, hi => by
    have h' : |x (k + 1) - (143 * c + 40000 * ∑ j ∈ range 401, w j * heZ (a j) k : ℤ)| ≤ (143 * ρ + 40000 * (e * heV k) : ℕ) := by
      obtain ⟨a1, a2⟩ := abs_le.1 h; obtain ⟨b1, b2⟩ := abs_le.1 (step k)
      rw [abs_le]; push_cast at *; constructor <;> linarith
    simp only [runL, forceInt_eq, force_eq, stepL_eq, lanes_next hM, lanes_sum hM a w k (small k (by omega))]
    cases i with
    | zero =>
      rw [List.getD_cons_zero, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
      have := abs_sub_abs_le_abs_sub (x (k + 1)) (143 * c + 40000 * ∑ j ∈ range 401, w j * heZ (a j) k : ℤ)
      linarith
    | succ i =>
      rw [List.getD_cons_succ, show k + 1 + (i + 1) = k + 1 + 1 + i by omega]
      exact runL_bound hM small step n (k + 1) _ _ (by omega) h' i (by omega)

theorem runL_length (M w n k l c ρ V V') : (runL M w n k l c ρ V V').length = n := by
  induction n generalizing k l c ρ V V' with
  | zero => rfl
  | succ n ih => simp [runL, forceInt_eq, force_eq, stepL_eq, ih]
end AllLive.Witness
