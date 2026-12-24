import Mathlib

/-! # Four lanes in eight bits, on integer coordinates

Elements of ℤ[z]/(z^8 + z^4 + z^3 + z + 1) as vectors of eight integers, a solution of the equations of an embedding modulo 2, a right inverse of their
Jacobian modulo 2, and Hensel's step. -/
namespace LargeTables.Proof.Lanes
open Finset

abbrev Vec := Fin 8 → ℤ
/-- The coordinates of z^m, for m under 15. -/
def pw (m : ℕ) (k : Fin 8) : ℤ := ([[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [-1, -1, 0, -1, -1, 0, 0, 0], [0, -1, -1, 0, -1, -1, 0, 0], [0, 0, -1, -1, 0, -1, -1, 0], [0, 0, 0, -1, -1, 0, -1, -1], [1, 1, 0, 1, 0, -1, 0, -1], [1, 2, 1, 1, 2, 0, -1, 0], [0, 1, 2, 1, 1, 2, 0, -1]].getD m []).getD k.val 0
def dbl (a : Vec) : Vec := ![-a 7, a 0 - a 7, a 1, a 2 - a 7, a 3 - a 7, a 4, a 5, a 6]
def mulv (a b : Vec) : Vec := fun k => ∑ s : Fin 8, ∑ t : Fin 8, a s * b t * pw (s + t) k
/-- The binary digits. -/
def digits (a : ℕ) : Vec := fun k => (a.testBit k).toNat
def dot (a b : Vec) : ℤ := ∑ k, a k * b k

theorem pw_zero : pw 0 = Pi.single 0 1 := by funext k; revert k; decide +kernel
theorem pw_succ : ∀ m < 14, ∀ k, pw (m + 1) k = dbl (pw m) k := by decide +kernel
theorem pw_low : ∀ m k : Fin 8, pw m k = if k = m then 1 else 0 := by decide +kernel

/-- An inverse modulo 2. -/
def inv (a : ℕ) : ℕ := [0, 1, 141, 246, 203, 82, 123, 209, 232, 79, 41, 192, 176, 225, 229, 199, 116, 180, 170, 75, 153, 43, 96, 95, 88, 63, 253, 204, 255, 64, 238, 178, 58, 110, 90, 241, 85, 77, 168, 201, 193, 10, 152, 21, 48, 68, 162, 194, 44, 69, 146, 108, 243, 57, 102, 66, 242, 53, 32, 111, 119, 187, 89, 25, 29, 254, 55, 103, 45, 49, 245, 105, 167, 100, 171, 19, 84, 37, 233, 9, 237, 92, 5, 202, 76, 36, 135, 191, 24, 62, 34, 240, 81, 236, 97, 23, 22, 94, 175, 211, 73, 166, 54, 67, 244, 71, 145, 223, 51, 147, 33, 59, 121, 183, 151, 133, 16, 181, 186, 60, 182, 112, 208, 6, 161, 250, 129, 130, 131, 126, 127, 128, 150, 115, 190, 86, 155, 158, 149, 217, 247, 2, 185, 164, 222, 106, 50, 109, 216, 138, 132, 114, 42, 20, 159, 136, 249, 220, 137, 154, 251, 124, 46, 195, 143, 184, 101, 72, 38, 200, 18, 74, 206, 231, 210, 98, 12, 224, 31, 239, 17, 117, 120, 113, 165, 142, 118, 61, 189, 188, 134, 87, 11, 40, 47, 163, 218, 212, 228, 15, 169, 39, 83, 4, 27, 252, 172, 230, 122, 7, 174, 99, 197, 219, 226, 234, 148, 139, 196, 213, 157, 248, 144, 107, 177, 13, 214, 235, 198, 14, 207, 173, 8, 78, 215, 227, 93, 80, 30, 179, 91, 35, 56, 52, 104, 70, 3, 140, 221, 156, 125, 160, 205, 26, 65, 28].getD a 0
theorem mul_inv : ∀ a < 256, a ≠ 0 → ∀ k, (mulv (digits a) (digits (inv a)) k - pw 0 k) % 2 = 0 := by decide +kernel

/-- The dual basis for the top coordinate. -/
def dualv (u : Fin 8) : Vec := fun k => if u.val + k.val + 1 ∈ [1, 3, 4, 8] then 1 else 0
theorem dual_pairs : ∀ t u : Fin 8, ∑ s : Fin 8, dualv u s * pw (t + s) 7 = if t = u then 1 else 0 := by decide +kernel

/-- The unknowns: the images of three lanes, and the rows of out. -/
abbrev Unk := (Fin 3 → Vec) × (Fin 4 → Vec)
/-- The images of all four lanes, which sum to e. -/
def lanes (e : Vec) (v : Fin 3 → Vec) : Fin 4 → Vec := Fin.cons (e - ∑ i, v i) v
def eqn (x : Unk) (i j l : Fin 4) : ℤ := dot (x.2 l) (mulv (lanes (pw 0) x.1 i) (lanes (pw 0) x.1 j)) - if i = j ∧ j = l then 1 else 0
def start : Unk := (fun i => digits ([208, 98, 219].getD i 0), fun l => digits ([39, 59, 45, 207].getD l 0))
theorem start_eqn : ∀ i j l, eqn start i j l % 2 = 0 := by decide +kernel
/-- The Jacobian at x. -/
def jac (x t : Unk) (i j l : Fin 4) : ℤ := dot (t.2 l) (mulv (lanes (pw 0) x.1 i) (lanes (pw 0) x.1 j)) +
  dot (x.2 l) (mulv (lanes (pw 0) x.1 i) (lanes 0 t.1 j)) + dot (x.2 l) (mulv (lanes 0 t.1 i) (lanes (pw 0) x.1 j))
def table (i j l : Fin 4) : ℕ := [520120424, 64424887643, 16829998161676, 4222124919557821, 104, 208, 403726925901, 403726926030, 26624, 68719854987, 25088, 68719867019, 654016, 335007449296, 335007865700, 922971, 0, 0, 0, 0, 50358376, 81604756827, 3702261834317, 844759937971269, 71035558719, 53456, 25186, 269032253, 71304016727, 333195, 337323736430, 923008, 0, 0, 0, 0, 0, 0, 0, 0, 352348264, 21475214683, 5834881883916, 1407375152451261, 68988242327, 71303226367, 235712, 970331, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2164914856, 118548199076, 12165663434211, 3096628470799125].getD (16 * i + 4 * j + l) 0
def undo (i j l : Fin 4) : Unk := (fun a => digits (table i j l >>> (8 * a.val)), fun b => digits (table i j l >>> (24 + 8 * b.val)))
def prods (i j : Fin 4) : Vec := fun k => mulv (lanes (pw 0) start.1 i) (lanes (pw 0) start.1 j) k % 2
def mixed (l i : Fin 4) : Vec := fun s => (∑ k, start.2 l k * ∑ a : Fin 8, lanes (pw 0) start.1 i a * pw (a + s) k) % 2
def prodsT (i j : Fin 4) : ℕ := [135, 21, 58, 192, 21, 42, 116, 155, 58, 116, 195, 239, 192, 155, 239, 111].getD (4 * i + j) 0
def mixedT (l i : Fin 4) : ℕ := [157, 206, 202, 190, 94, 175, 4, 206, 148, 202, 7, 116, 224, 112, 190, 225].getD (4 * l + i) 0
theorem prods_eq : ∀ i j k, prods i j k = digits (prodsT i j) k := by decide +kernel
theorem mixed_eq : ∀ l i s, mixed l i s = digits (mixedT l i) s := by decide +kernel
theorem undo_check : ∀ a b c i j l : Fin 4, i ≤ j → (dot ((undo a b c).2 l) (digits (prodsT i j)) + dot (lanes 0 (undo a b c).1 j) (digits (mixedT l i)) +
    dot (lanes 0 (undo a b c).1 i) (digits (mixedT l j)) - if a = i ∧ b = j ∧ c = l then 1 else 0) % 2 = 0 := by decide +kernel

/-! ## Bilinearity -/
theorem mulv_add (a a' b : Vec) : mulv (a + a') b = mulv a b + mulv a' b := by
  funext k; simp only [mulv, Pi.add_apply, add_mul, sum_add_distrib]
theorem mulv_add' (a b b' : Vec) : mulv a (b + b') = mulv a b + mulv a b' := by
  funext k; simp only [mulv, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
theorem mulv_smul (c : ℤ) (a b : Vec) : mulv (c • a) b = c • mulv a b := by
  funext k; simp only [mulv, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
theorem mulv_smul' (c : ℤ) (a b : Vec) : mulv a (c • b) = c • mulv a b := by
  funext k; simp only [mulv, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem dot_add (a a' b : Vec) : dot (a + a') b = dot a b + dot a' b := by simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
theorem dot_add' (a b b' : Vec) : dot a (b + b') = dot a b + dot a b' := by simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
theorem dot_smul (c : ℤ) (a b : Vec) : dot (c • a) b = c * dot a b := by simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
theorem dot_smul' (c : ℤ) (a b : Vec) : dot a (c • b) = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem lanes_add (e e' : Vec) (v v' : Fin 3 → Vec) (i : Fin 4) : lanes (e + e') (v + v') i = lanes e v i + lanes e' v' i := by
  cases i using Fin.cases <;> simp [lanes, sum_add_distrib]; abel
theorem lanes_smul (c : ℤ) (v : Fin 3 → Vec) (i : Fin 4) : lanes 0 (c • v) i = c • lanes 0 v i := by
  cases i using Fin.cases <;> simp [lanes, smul_sum]
theorem sum_lanes (e : Vec) (v : Fin 3 → Vec) : ∑ i, lanes e v i = e := by simp [lanes, Fin.sum_univ_succ]

theorem eqn_move (x t : Unk) (c : ℤ) (i j l : Fin 4) : ∃ r, eqn (x + c • t) i j l = eqn x i j l + c * jac x t i j l + c ^ 2 * r := by
  have h (i : Fin 4) : lanes (pw 0) (x + c • t).1 i = lanes (pw 0) x.1 i + c • lanes 0 t.1 i := by
    rw [← lanes_smul, ← lanes_add, add_zero]; rfl
  refine ⟨dot (t.2 l) (mulv (lanes (pw 0) x.1 i) (lanes 0 t.1 j)) + dot (t.2 l) (mulv (lanes 0 t.1 i) (lanes (pw 0) x.1 j)) +
    dot (x.2 l) (mulv (lanes 0 t.1 i) (lanes 0 t.1 j)) + c * dot (t.2 l) (mulv (lanes 0 t.1 i) (lanes 0 t.1 j)), ?_⟩
  have h' : (x + c • t).2 l = x.2 l + c • t.2 l := rfl
  simp only [eqn, jac, h, h', mulv_add, mulv_add', mulv_smul, mulv_smul', dot_add, dot_add', dot_smul, dot_smul']
  ring
/-- The Jacobian as a linear map. -/
def jacL (x : Unk) (i j l : Fin 4) : Unk →ₗ[ℤ] ℤ where
  toFun t := jac x t i j l
  map_add' t t' := by
    have h (i : Fin 4) : lanes 0 (t + t').1 i = lanes 0 t.1 i + lanes 0 t'.1 i := by rw [← lanes_add, add_zero]; rfl
    have h' : (t + t').2 l = t.2 l + t'.2 l := rfl
    simp only [jac, h, h', mulv_add, mulv_add', dot_add, dot_add']; ring
  map_smul' c t := by
    have h (i : Fin 4) : lanes 0 (c • t).1 i = c • lanes 0 t.1 i := lanes_smul ..
    have h' : (c • t).2 l = c • t.2 l := rfl
    simp only [jac, h, h', mulv_smul, mulv_smul', dot_smul, dot_smul', RingHom.id_apply, smul_eq_mul]; ring

/-- The Jacobian moves by a multiple of c with its point. -/
theorem jac_move (x y t : Unk) (c : ℤ) (i j l : Fin 4) : c ∣ jac (x + c • y) t i j l - jac x t i j l := by
  have h (i : Fin 4) : lanes (pw 0) (x + c • y).1 i = lanes (pw 0) x.1 i + c • lanes 0 y.1 i := by
    rw [← lanes_smul, ← lanes_add, add_zero]; rfl
  have h' : (x + c • y).2 l = x.2 l + c • y.2 l := rfl
  simp only [jac, h, h', mulv_add, mulv_add', mulv_smul, mulv_smul', dot_add, dot_add', dot_smul, dot_smul']
  refine ⟨dot (t.2 l) (mulv (lanes (pw 0) x.1 i) (lanes 0 y.1 j)) + dot (t.2 l) (mulv (lanes 0 y.1 i) (lanes (pw 0) x.1 j)) +
    c * dot (t.2 l) (mulv (lanes 0 y.1 i) (lanes 0 y.1 j)) + dot (x.2 l) (mulv (lanes 0 y.1 i) (lanes 0 t.1 j)) +
    dot (y.2 l) (mulv (lanes (pw 0) x.1 i) (lanes 0 t.1 j)) + c * dot (y.2 l) (mulv (lanes 0 y.1 i) (lanes 0 t.1 j)) +
    dot (x.2 l) (mulv (lanes 0 t.1 i) (lanes 0 y.1 j)) + dot (y.2 l) (mulv (lanes 0 t.1 i) (lanes (pw 0) x.1 j)) +
    c * dot (y.2 l) (mulv (lanes 0 t.1 i) (lanes 0 y.1 j)), ?_⟩
  ring

theorem dot_emod (a b : Vec) : (2 : ℤ) ∣ dot a b - dot a fun k => b k % 2 := by
  simp only [dot, ← sum_sub_distrib, ← mul_sub]
  exact dvd_sum fun k _ => Dvd.dvd.mul_left (by omega) _
theorem dot_mulv (o a t : Vec) : dot o (mulv a t) = dot t fun s => ∑ k, o k * ∑ r : Fin 8, a r * pw (r + s) k := by
  simp only [dot, mulv, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun s k => ∑ r : Fin 8, t s * (o k * (a r * pw (r + s) k)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem mulv_comm (a b : Vec) : mulv a b = mulv b a := by
  funext k; simp only [mulv]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm, mul_comm (a _)]

theorem jac_undo (a b c i j l : Fin 4) (h : i ≤ j) : (2 : ℤ) ∣ jac start (undo a b c) i j l - if a = i ∧ b = j ∧ c = l then 1 else 0 := by
  have e := Int.dvd_of_emod_eq_zero (undo_check a b c i j l h)
  have p : digits (prodsT i j) = prods i j := (funext (prods_eq i j)).symm
  have m (i) : digits (mixedT l i) = mixed l i := (funext (mixed_eq l i)).symm
  rw [p, m, m] at e
  have e₁ := dot_emod ((undo a b c).2 l) (mulv (lanes (pw 0) start.1 i) (lanes (pw 0) start.1 j))
  have e₂ (i j) := dot_emod (lanes 0 (undo a b c).1 j) fun s => ∑ k, start.2 l k * ∑ r : Fin 8, lanes (pw 0) start.1 i r * pw (r + s) k
  rw [jac, mulv_comm (lanes 0 _ i), dot_mulv (start.2 l), dot_mulv (start.2 l)]
  have := dvd_add (dvd_add (dvd_add e e₁) (e₂ i j)) (e₂ j i)
  refine (congrArg _ ?_).mp this
  unfold prods mixed
  ring

/-- Hensel's step. -/
theorem step (n : ℕ) (x y : Unk) (hx : x = start + (2 : ℤ) • y) (h : ∀ i j l, i ≤ j → (2 : ℤ) ^ (n + 1) ∣ eqn x i j l) :
    ∃ t : Unk, ∀ i j l, i ≤ j → (2 : ℤ) ^ (n + 2) ∣ eqn (x + (2 : ℤ) ^ (n + 1) • t) i j l := by
  let r (e : Fin 4 × Fin 4 × Fin 4) : ℤ := eqn x e.1 e.2.1 e.2.2 / 2 ^ (n + 1)
  refine ⟨∑ e, (-r e) • undo e.1 e.2.1 e.2.2, fun i j l hij => ?_⟩
  obtain ⟨s, hs⟩ := eqn_move x (∑ e, (-r e) • undo e.1 e.2.1 e.2.2) (2 ^ (n + 1)) i j l
  have e : eqn x i j l = 2 ^ (n + 1) * r (i, j, l) := (Int.mul_ediv_cancel' (h i j l hij)).symm
  have two : (2 : ℤ) ∣ r (i, j, l) + jac x (∑ e, (-r e) • undo e.1 e.2.1 e.2.2) i j l := by
    have lin : jac x (∑ e, (-r e) • undo e.1 e.2.1 e.2.2) i j l = ∑ e, -r e * jac x (undo e.1 e.2.1 e.2.2) i j l := by
      have := map_sum (jacL x i j l) (fun e => (-r e) • undo e.1 e.2.1 e.2.2) univ
      simp only [map_smul, smul_eq_mul] at this
      exact this
    have one : r (i, j, l) = ∑ e : Fin 4 × Fin 4 × Fin 4, r e * if e.1 = i ∧ e.2.1 = j ∧ e.2.2 = l then 1 else 0 := by
      rw [sum_eq_single (i, j, l) (fun e _ ne => by rw [if_neg fun a => ne (Prod.ext a.1 (Prod.ext a.2.1 a.2.2)), mul_zero]) (by simp)]; simp
    rw [lin, one, ← sum_add_distrib]
    refine dvd_sum fun e _ => ?_
    have := dvd_add (hx ▸ jac_move start y (undo e.1 e.2.1 e.2.2) 2 i j l) (jac_undo e.1 e.2.1 e.2.2 i j l hij)
    obtain ⟨k, hk⟩ := this
    exact ⟨-r e * k, by linear_combination -r e * hk⟩
  obtain ⟨k, hk⟩ := two
  exact ⟨k + 2 ^ n * s, by rw [hs, e]; linear_combination 2 ^ (n + 1) * hk⟩

/-- **A compatible family of solutions.** -/
theorem exists_family : ∃ x : ℕ → Unk, (∀ n i j l, i ≤ j → (2 : ℤ) ^ (n + 1) ∣ eqn (x n) i j l) ∧
    ∀ m n, m ≤ n → ∃ t : Unk, x n = x m + (2 : ℤ) ^ (m + 1) • t := by
  let S (n : ℕ) := {x : Unk // (∃ y : Unk, x = start + (2 : ℤ) • y) ∧ ∀ i j l, i ≤ j → (2 : ℤ) ^ (n + 1) ∣ eqn x i j l}
  have up (n) (x : S n) : ∃ x' : S (n + 1), ∃ t : Unk, x'.1 = x.1 + (2 : ℤ) ^ (n + 1) • t := by
    obtain ⟨x, ⟨y, hy⟩, h⟩ := x
    obtain ⟨t, ht⟩ := step n x y hy h
    exact ⟨⟨_, ⟨y + (2 : ℤ) ^ n • t, by rw [hy, smul_add, smul_smul, ← pow_succ', add_assoc]⟩, ht⟩, t, rfl⟩
  choose nxt hn using up
  let x : (n : ℕ) → S n := fun n => n.rec ⟨start, ⟨0, by simp⟩, fun i j l _ => by simpa using Int.dvd_of_emod_eq_zero (start_eqn i j l)⟩ nxt
  refine ⟨fun n => (x n).1, fun n => (x n).2.2, fun m n h => ?_⟩
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ n h ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := hn n (x n)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨t + (2 : ℤ) ^ d • u, by
      show (x (m + d + 1)).1 = (x m).1 + _
      rw [show (x (m + d + 1)).1 = _ from hu, show (x (m + d)).1 = _ from ht, smul_add, smul_smul, ← pow_add, add_assoc]; congr 4; omega⟩

end LargeTables.Proof.Lanes
