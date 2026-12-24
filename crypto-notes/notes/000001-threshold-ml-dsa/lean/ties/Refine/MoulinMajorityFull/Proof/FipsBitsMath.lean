import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Bytes.Encoding
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Bits
open Common (Bytes)

def win (x a h : ℕ) : ℕ := x / 2 ^ a % 2 ^ h
def packed (b : ℕ) (l : List ℕ) : ℕ := Nat.ofDigits (2 ^ b) l
def num (y : Bytes) : ℕ := packed 8 (y.map (·.val))
def wrote (b : ℕ) (l : List ℕ) : Bytes := le ((b * l.length + 7) / 8) (packed b l)
def taken (b n : ℕ) (y : Bytes) : List ℕ := List.ofFn fun i : Fin n => win (num y) (b * i) b

theorem win_lt (x a h : ℕ) : win x a h < 2 ^ h := Nat.mod_lt _ (by positivity)
@[simp] theorem win_zero (x a : ℕ) : win x a 0 = 0 := by simp [win, Nat.mod_one]
theorem win_add (x a h k : ℕ) : win x a (h + k) = win x a h + 2 ^ h * win x (a + h) k := by
  simp only [win, pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul]
theorem win_mod (x a : ℕ) {h k : ℕ} (hk : k ≤ h) : win x a h % 2 ^ k = win x a k :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk)
theorem win_div (x a : ℕ) {h k : ℕ} (hk : k ≤ h) : win x a h / 2 ^ k = win x (a + k) (h - k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [win_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (win_lt ..), Nat.add_sub_cancel_left, zero_add]
theorem win_win (x a : ℕ) {h c k : ℕ} (hk : c + k ≤ h) : win (win x a h) c k = win x (a + c) k := by
  rw [show win (win x a h) c k = win x a h / 2 ^ c % 2 ^ k from rfl, win_div _ _ (by omega), win_mod _ _ (by omega)]
theorem win_or (x a h k : ℕ) : win x a h ||| win x (a + h) k <<< h = win x a (h + k) := by
  rw [win_add, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm (win x a h), Nat.two_pow_add_eq_or_of_lt (win_lt ..), Nat.or_comm]
theorem win_of_lt {x a h : ℕ} (hx : x < 2 ^ (a + h)) : win x a h = x / 2 ^ a :=
  Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
theorem win_start (x h : ℕ) : win x 0 h = x % 2 ^ h := by simp [win]

@[simp] theorem packed_nil (b : ℕ) : packed b [] = 0 := rfl
theorem packed_cons (b x : ℕ) (l : List ℕ) : packed b (x :: l) = x + 2 ^ b * packed b l := rfl
theorem packed_lt {b : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x < 2 ^ b) → packed b l < 2 ^ (b * l.length)
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := packed_lt (l := l) fun y hy => h y (by simp [hy])
    rw [packed_cons, List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (b * _))]
    calc x + 2 ^ b * packed b l < 2 ^ b * (packed b l + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ h2
theorem win_packed {b : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x < 2 ^ b) → ∀ i, win (packed b l) (b * i) b = l.getD i 0
  | [], _, i => by simp [win]
  | x :: l, h, 0 => by simp [win, packed_cons, Nat.mod_eq_of_lt (h x (by simp))]
  | x :: l, h, i + 1 => by
    rw [List.getD_cons_succ, ← win_packed (fun y hy => h y (by simp [hy])) i, packed_cons, win, win, Nat.mul_succ,
      Nat.add_comm (b * i), pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (h x (by simp)), zero_add]
theorem packed_wins (b x : ℕ) : ∀ n a, packed b (List.ofFn fun i : Fin n => win x (a + b * i) b) = win x a (b * n)
  | 0, _ => by simp
  | n + 1, a => by
    rw [List.ofFn_succ, packed_cons, Nat.mul_succ, Nat.add_comm (b * n), win_add, ← packed_wins b x n (a + b)]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm b]
theorem packed_ofFn (b : ℕ) : ∀ {n : ℕ} (x : Fin n → ℕ), packed b (List.ofFn x) = ∑ i, x i * 2 ^ (b * i.val)
  | 0, _ => by simp
  | n + 1, x => by
    rw [List.ofFn_succ, packed_cons, packed_ofFn b, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, Nat.mul_zero, pow_zero, Nat.mul_one, Fin.val_succ, Nat.mul_succ, pow_add]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring

theorem le_ofFn (m x : ℕ) : le m x = List.ofFn fun j : Fin m => .ofNat 256 (x / 256 ^ j.val) :=
  List.ext_getElem (by simp [le]) fun i _ _ => by simp [le]
@[simp] theorem le_length (m x : ℕ) : (le m x).length = m := by simp [le]
theorem le_val (m x : ℕ) : (le m x).map (·.val) = List.ofFn fun j : Fin m => win x (8 * j) 8 := by
  simp only [le_ofFn, List.map_ofFn, win, pow_mul]; rfl
theorem vals_inj {y z : Bytes} (h : y.map (·.val) = z.map (·.val)) : y = z :=
  List.map_injective_iff.2 Fin.val_injective h
theorem vals_lt (y : Bytes) : ∀ x ∈ y.map (·.val), x < 2 ^ 8 := by
  simp only [List.mem_map]; rintro _ ⟨c, -, rfl⟩; exact c.isLt
theorem num_lt (y : Bytes) : num y < 2 ^ (8 * y.length) := by simpa [num] using packed_lt (vals_lt y)
theorem win_num (y : Bytes) (i : ℕ) : win (num y) (8 * i) 8 = (y.getD i 0).val := by
  rw [num, win_packed (vals_lt y)]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases y[i]? <;> rfl
theorem num_le (m x : ℕ) : num (le m x) = x % 2 ^ (8 * m) := by
  rw [num, le_val, ← win_start, ← packed_wins]; simp
theorem le_num (y : Bytes) : le y.length (num y) = y := vals_inj <| by
  rw [le_val]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [win_num, List.getD_eq_getElem?_getD]
theorem le_succ (m x : ℕ) : le (m + 1) x = le m x ++ [.ofNat 256 (x / 2 ^ (8 * m))] := by
  simp only [le_ofFn, List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, pow_mul]; rfl
theorem le_add (m x : ℕ) : ∀ k, le (m + k) x = le m x ++ le k (x / 2 ^ (8 * m))
  | 0 => by simp [le]
  | k + 1 => by
    rw [← Nat.add_assoc, le_succ, le_succ, le_add m x k, List.append_assoc, Nat.div_div_eq_div_mul,
      ← pow_add, Nat.mul_add]
theorem le_win {m h : ℕ} (x a : ℕ) (hm : 8 * m ≤ h) : le m (win x a h) = le m (x / 2 ^ a) := vals_inj <| by
  rw [le_val, le_val]
  refine congrArg _ (funext fun j => ?_)
  have := j.isLt
  rw [win_win _ _ (by omega), win, win, Nat.div_div_eq_div_mul, pow_add]

@[simp] theorem wrote_length (b : ℕ) (l : List ℕ) : (wrote b l).length = (b * l.length + 7) / 8 := le_length ..
@[simp] theorem taken_length (b n : ℕ) (y : Bytes) : (taken b n y).length = n := by simp [taken]
theorem taken_lt {b n : ℕ} {y : Bytes} : ∀ x ∈ taken b n y, x < 2 ^ b := by
  simp only [taken, List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact win_lt ..
theorem num_wrote {b : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ b) : num (wrote b l) = packed b l := by
  rw [wrote, num_le, Nat.mod_eq_of_lt ((packed_lt h).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem taken_wrote {b : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ b) : taken b l.length (wrote b l) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [taken, num_wrote h, win_packed h, List.getD_eq_getElem?_getD]
theorem wrote_taken {b n : ℕ} {y : Bytes} (hl : y.length = (b * n + 7) / 8) (hy : num y < 2 ^ (b * n)) :
    wrote b (taken b n y) = y := by
  have := packed_wins b (num y) n 0
  simp only [Nat.zero_add] at this
  rw [wrote, taken_length, taken, this, win_start, Nat.mod_eq_of_lt hy, ← hl, le_num]
theorem closed_iff {k : ℕ} {y : Bytes} (hl : y.length = (k + 7) / 8) :
    num y < 2 ^ k ↔ k % 8 = 0 ∨ (y ≠ [] ∧ (y.getD (y.length - 1) 0).val / 2 ^ (k % 8) = 0) := by
  have h1 := num_lt y
  by_cases hk : k % 8 = 0
  · simp only [hk, true_or, iff_true]; rwa [show 8 * y.length = k by omega] at h1
  · have hy : y ≠ [] := by rintro rfl; simp at hl; omega
    have e : 8 * (y.length - 1) + k % 8 = k := by omega
    have e' : 8 * (y.length - 1) + 8 = 8 * y.length := by omega
    rw [← win_num, win_of_lt (e' ▸ h1), Nat.div_div_eq_div_mul, ← pow_add, e]
    simp [hk, hy, Nat.div_eq_zero_iff]
end Refine.MoulinMajorityFull.Bits
