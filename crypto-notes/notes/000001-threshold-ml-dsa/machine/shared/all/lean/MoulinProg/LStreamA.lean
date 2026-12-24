import MoulinProg.LBytes
import MoulinProg.LStreamCode
import Calls.Coins
/-! Digits of chunks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle)

theorem ls_num_le (b : Bytes) : num b = Num.le b 0 b.length := by
  induction b with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, Threshold.Num.le_cons, ← ih]; rfl
theorem num_cut {b : Bytes} {o n : Nat} (h : o + n ≤ b.length) : num (cut b o n) = Num.le b o n := by
  rw [ls_num_le, cut, List.length_take, List.length_drop, Nat.min_eq_left (by omega), le_take (by omega), le_drop]; rfl
/-- The number in the first i limbs of lane j. -/
def lane (l : Vec) (j : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => lane l j i + rd l (32 * i + j) * 2 ^ (32 * i)
theorem lane_same {l l' : Vec} {j i : Nat} (h : ∀ u, u < i → rd l (32 * u + j) = rd l' (32 * u + j)) : lane l j i = lane l' j i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [lane, lane, ih fun u hu => h u (by omega), h i (by omega)]
theorem lane_lt {l : Vec} (h : Bnd l (2 ^ 32)) (j i : Nat) : lane l j i < 2 ^ (32 * i) := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih =>
    have := Nat.mul_le_mul_right (2 ^ (32 * i)) (Nat.le_pred_of_lt (h (32 * i + j)))
    rw [lane, Nat.mul_add, Nat.pow_add]
    generalize 2 ^ (32 * i) = m at *
    simp only [Nat.pred_eq_sub_one] at this; omega
theorem lane_le {l : Vec} {s : Bytes} {j i : Nat} (h : ∀ u, u < i → rd l (32 * u + j) = Num.le s (64 * j + 4 * u) 4) :
    lane l j i = Num.le s (64 * j) (4 * i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [lane, ih fun u hu => h u (by omega), h i (by omega), Nat.mul_add 4, le_split, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    congr 3; omega
/-- The product by r is done for the limbs below place z. -/
def Carried (r : Nat) (l0 l c : Vec) (z : Nat) : Prop :=
  (∀ j, j < 32 → lane l j ((z + 31 - j) / 32) + rd c j * 2 ^ (32 * ((z + 31 - j) / 32)) = lane l0 j ((z + 31 - j) / 32) * r) ∧
  (∀ y, z ≤ y → rd l y = rd l0 y) ∧ Bnd l (2 ^ 32) ∧ Bnd c (2 ^ 45)
theorem Carried.step {r i j x y : Nat} {l0 l c : Vec} (h : Carried r l0 l c (32 * i + j)) (hj : j < 32) (hi : i < 16) (sl : l.size = 512)
    (sc : c.size = 32) (hx : x < 2 ^ 32) (hy : y < 2 ^ 45) (e : x + y * 2 ^ 32 = rd l (32 * i + j) * r + rd c j) :
    Carried r l0 (wr l (32 * i + j) x) (wr c j y) (32 * i + j + 1) := by
  obtain ⟨a, b, b1, b2⟩ := h
  refine ⟨fun k hk => ?_, fun z hz => by rw [rd_wr, if_neg (by omega)]; exact b z (by omega), b1.wr hx, b2.wr hy⟩
  by_cases ek : k = j
  · subst ek
    have a' := a k hk
    rw [show (32 * i + k + 31 - k) / 32 = i by omega] at a'
    rw [show (32 * i + k + 1 + 31 - k) / 32 = i + 1 by omega, lane, lane, rd_wr, if_pos (by omega), rd_wr, if_pos (by omega),
      lane_same (l' := l) fun u hu => by rw [rd_wr, if_neg (by omega)], ← b _ (Nat.le_refl _), Nat.mul_add 32, Nat.pow_add]
    generalize 2 ^ (32 * i) = m at *
    grind
  · rw [show (32 * i + j + 1 + 31 - k) / 32 = (32 * i + j + 31 - k) / 32 by omega, rd_wr, if_neg (by omega),
      lane_same (l' := l) fun u hu => by rw [rd_wr, if_neg (by omega)]]
    exact a k hk
theorem top_digit {x r k M a c : Nat} (h : a + c * M = x * r ^ k % M * r) (lt : a < M) : c = x * r ^ k % M * r / M ∧ a = x * r ^ (k + 1) % M := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mod_mul_mod (x * r ^ k) r, ← h]
  exact ⟨by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]⟩
theorem digits_spec {a s : Vec} {n r : Nat} (ha : a.size = 32 * n) (hs : s.size = 2048) (bs : Bnd s 256) (hn : n ≤ 16) (hr : r < 2 ^ 44) :
    j_digits.Does O [n, r] [a, s] fun _ out => Is (out 0) (32 * n) fun t => digit r (num (cut s.toList (64 * (t / n)) 64)) (t % n) := by
  vc_start
  vc
  vc_for Bnd l (2 ^ 32) ∧ ∀ v u, v < j → u < 16 → rd l (32 * u + v) = Num.le s.toList (64 * v + 4 * u) 4
  · exact ⟨Bnd.zeros (by decide), fun v u h => by omega⟩
  · vc_for Bnd l (2 ^ 32) ∧ ∀ v u, v < 32 → u < 16 → (v < j ∨ v = j ∧ u < i) → rd l (32 * u + v) = Num.le s.toList (64 * v + 4 * u) 4
    · exact ⟨inv.1, fun v u _ hu h => inv.2 v u (by omega) hu⟩
    · vc
      refine ⟨inv.1.wr h_load32.2, fun v u hv hu h => ?_⟩
      rw [rd_wr]; split
      · rw [h_load32.1, le_slice_zero (Nat.le_refl _)]; congr 1; omega
      · exact inv.2 v u hv hu (by omega)
    · vc
      exact ⟨inv.1, fun v u hv hu => inv.2 v u (by omega) hu (by omega)⟩
  · vc_for Bnd l (2 ^ 32) ∧ (∀ v, v < 32 → lane l v 16 = num (cut s.toList (64 * v) 64) * r ^ k % 2 ^ 512) ∧
      ∀ v u, v < 32 → u < k → rd a (n * v + u) = digit r (num (cut s.toList (64 * v) 64)) u
    · refine ⟨inv.1, fun v hv => ?_, fun v u _ h => by omega⟩
      have := lane_lt inv.1 v 16
      have e := lane_le (i := 16) fun u hu => inv.2 v u hv hu
      rw [num_cut (by rw [length_toList']; omega), Nat.pow_zero, Nat.mul_one, ← e, Nat.mod_eq_of_lt this]
    · obtain ⟨i1, i2, i3⟩ := inv
      vc_step 1
      obtain ⟨l0, e0⟩ : ∃ l0, l0 = l := ⟨_, rfl⟩
      rw [← e0] at i2
      vc_for Carried r l0 l c (32 * i)
      · subst e0
        refine ⟨fun v hv => ?_, fun _ _ => rfl, i1, Bnd.zeros (by decide)⟩
        rw [show (32 * 0 + 31 - v) / 32 = 0 by omega, rd_zeros]; simp [lane]
      · vc_step 1
        subst ho
        vc_for Carried r l0 l c (32 * i + j)
        · exact inv
        · have b1 := inv.2.2.1 (32 * i + j); have b2 := inv.2.2.2 j
          have q0 : rd l (32 * i + j) * p0 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
          have q1 : rd l (32 * i + j) * p1 ≤ 2 ^ 32 * (2 ^ 12 - 1) := Nat.mul_le_mul (by omega) (by omega)
          vc_step 2
          subst hy hz
          vc
          refine inv.step hi_j hi_i (by assumption) (by assumption) (by omega) (by omega) ?_
          have e : rd l (32 * i + j) * r = rd l (32 * i + j) * p0 + rd l (32 * i + j) * p1 * 2 ^ 32 := by
            rw [Nat.mul_assoc, ← Nat.mul_add]; congr 1; omega
          omega
        · vc
          exact inv
      · have k1 : ∀ v, v < 32 → rd c v = digit r (num (cut s.toList (64 * v) 64)) k ∧
            lane l v 16 = num (cut s.toList (64 * v) 64) * r ^ (k + 1) % 2 ^ 512 := fun v hv => by
          have a' := inv.1 v hv
          have lt := lane_lt inv.2.2.1 v 16
          rw [show (32 * 16 + 31 - v) / 32 = 16 by omega, i2 v hv] at a'
          exact top_digit a' lt
        have b0 := inv.2.2.1
        vc_for ∀ v u, v < 32 → (u < k ∨ u = k ∧ v < j) → rd a (n * v + u) = digit r (num (cut s.toList (64 * v) 64)) u
        · exact fun v u hv h => i3 v u hv (by omega)
        · have m1 : n * (j + 1) ≤ n * 32 := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add] at m1
          vc
          intro v u hv h
          rw [rd_wr]; split
          · next e =>
            have e1 : (n * v + u) / n = (n * j + k) / n := by rw [e.1]
            rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at e1
            obtain rfl : v = j := by omega
            obtain rfl : u = k := by omega
            exact (k1 _ hv).1
          · next e =>
            refine inv v u hv ?_
            by_cases ev : v = j
            · subst ev; omega
            · omega
        · vc
          exact ⟨b0, fun v hv => (k1 v hv).2, fun v u hv hu => inv v u hv (by omega)⟩
    · vc
      refine ⟨by omega, fun t ht => ?_⟩
      have n0 : 0 < n := by omega
      have := inv.2.2 (t / n) (t % n) (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ n0)
      rwa [Nat.div_add_mod] at this
end Threshold.JPf
