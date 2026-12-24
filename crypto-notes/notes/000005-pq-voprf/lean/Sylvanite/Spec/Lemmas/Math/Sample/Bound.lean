import Mathlib.Tactic
import Sylvanite.Spec.Sample
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sample
/-! Bounds on the samplers' outputs that hold for all coins. -/
namespace Sylvanite.Sample
open Sylvanite.Spec.Sample

theorem top_lt {c k : ℕ} (hc : c < 2 ^ 128) (hk : k ≤ 60) : c / 2 ^ (128 - k) < 2 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show k + (128 - k) = 128 by omega]

theorem cosetRound_abs {k c : ℕ} {x b : ℤ} (w : BitVec 64) (hc : c < 2 ^ 128) (h1 : 1 ≤ k)
    (hk : k ≤ 60) (hx : |x| ≤ b) : |cosetRound k c x w| ≤ b / 2 ^ k + 2 := by
  have ht : ((c / 2 ^ (128 - k) : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast top_lt hc hk
  have hs : c / 2 ^ 127 ≤ 1 := by omega
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  have hh : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have ht2 : (2 : ℤ) ^ (k - 1) * (c / 2 ^ 127 : ℕ) ≤ (c / 2 ^ (128 - k) : ℕ) := by
    have : 2 ^ (k - 1) * (c / 2 ^ 127) ≤ c / 2 ^ (128 - k) := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_right_comm, ← pow_add,
        show k - 1 + (128 - k) = 127 by omega]
      exact Nat.mul_div_le _ _
    exact_mod_cast this
  have hb := Int.lt_ediv_add_one_mul_self b hp
  have hb' := Int.ediv_mul_le b hp.ne'
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hs0 : (0 : ℤ) ≤ (c / 2 ^ 127 : ℕ) := by positivity
  have hs1 : ((c / 2 ^ 127 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hs
  have ht0 : (0 : ℤ) ≤ (c / 2 ^ (128 - k) : ℕ) := by positivity
  have hq : (0 : ℤ) < 2 ^ (k - 1) := by positivity
  simp only [cosetRound]
  generalize ((c / 2 ^ 127 : ℕ) : ℤ) = s at *
  generalize ((c / 2 ^ (128 - k) : ℕ) : ℤ) = t at *
  generalize (2 : ℤ) ^ (k - 1) = H at *
  generalize (2 : ℤ) ^ k = K at *
  generalize b / K = q at *
  have hs' : s = 0 ∨ s = 1 := by omega
  rw [abs_le]
  constructor
  · rw [Int.le_ediv_iff_mul_le hp]
    rcases hs' with rfl | rfl <;> split_ifs <;> nlinarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp]
    rcases hs' with rfl | rfl <;> split_ifs <;> nlinarith

/-- Every step of the ladder has positive coefficients. -/
def Pos (l : Ladder) : Prop := ∀ z ∈ l, 0 < z.1 ∧ 0 < z.2

theorem pos_of_okFrom {W : ℤ} {l : Ladder} (h : l.okFrom W = true) : Pos l := by
  induction l generalizing W with
  | nil => simp [Pos]
  | cons z l ih =>
    simp only [Ladder.okFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [⟨h.1.1.1.1, h.1.1.1.2⟩, ih h.2 y hy]

theorem le_foldl_bound {l : Ladder} (h : Pos l) {b : ℤ} (hb : 0 ≤ b) :
    b ≤ l.foldl (fun b z => z.1 * b + 255 * z.2) b := by
  induction l generalizing b with
  | nil => simp
  | cons z l ih =>
    obtain ⟨h1, h2⟩ := h z (by simp)
    exact le_trans (by nlinarith) (ih (fun y hy => h y (by simp [hy])) (by positivity))

theorem pool_le_255 : ∀ (c : List (BitVec 64)), ∀ m ∈ pool c, m ≤ 255
  | [] => by simp [pool]
  | [_] => by simp [pool]
  | _ :: _ :: r => by
    simp only [pool, List.forall_mem_cons]
    exact ⟨List.countP_le_length.trans (by decide +kernel), pool_le_255 r⟩

theorem baseRun_abs (xs p : List ℕ) (hp : ∀ m ∈ p, m ≤ 255) : ∀ x ∈ baseRun xs p, |x| ≤ 255 := by
  have hs : ∀ x m : ℕ, m ≤ 255 → |signed x m| ≤ 255 := fun x m h => by
    unfold signed; split <;> simpa using h
  induction xs generalizing p with
  | nil => simp [baseRun]
  | cons x xs ih =>
    unfold baseRun
    split <;> rw [List.forall_mem_cons]
    · refine ⟨hs _ _ ?_, ih _ fun m hm => hp m (List.mem_of_mem_tail hm)⟩
      cases p with
      | nil => simp
      | cons m p => exact hp m (by simp)
    · exact ⟨hs _ _ (List.countP_le_length.trans (by decide +kernel)), ih _ hp⟩

theorem foldl_climb_abs {l : Ladder} (h : Pos l) {xs : List ℤ} (hx : ∀ x ∈ xs, |x| ≤ 255) {y b : ℤ}
    (hy : |y| ≤ b) : |(l.zip xs).foldl (fun y s => s.1.1 * y + s.1.2 * s.2) y| ≤
      l.foldl (fun b z => z.1 * b + 255 * z.2) b := by
  induction l generalizing xs y b with
  | nil => simpa using hy
  | cons z l ih =>
    cases xs with
    | nil => exact hy.trans (le_foldl_bound h ((abs_nonneg _).trans hy))
    | cons x xs =>
      obtain ⟨h1, h2⟩ := h z (by simp)
      refine ih (fun w hw => h w (by simp [hw])) (fun w hw => hx w (by simp [hw])) ?_
      have := hx x (by simp)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
      nlinarith

theorem bound_nonneg {l : Ladder} (hl : l.ok = true) : 0 ≤ l.bound := by
  simp only [Ladder.ok, Bool.and_eq_true] at hl
  exact le_trans (by norm_num) (le_foldl_bound (pos_of_okFrom hl.1) (b := 255) (by norm_num))

theorem gauss_abs {l : Ladder} (hl : l.ok = true) (n : ℕ) (coins : List (BitVec 64)) :
    ∀ x ∈ gauss l n coins, |x| ≤ l.bound := by
  have h0 := bound_nonneg hl
  simp only [Ladder.ok, Bool.and_eq_true] at hl
  simp only [gauss, List.forall_mem_map]
  intro i _
  have hb : ∀ x ∈ (base (coins.take (gaussWords l n))).drop (i * (l.length + 1)), |x| ≤ 255 :=
    fun x hx => baseRun_abs _ _ (pool_le_255 _) x (List.mem_of_mem_drop hx)
  generalize List.drop _ _ = xs at hb
  cases xs with
  | nil => simpa [climb] using h0
  | cons x xs =>
    exact foldl_climb_abs (pos_of_okFrom hl.1) (fun w hw => hb w (by simp [hw])) (hb x (by simp))

theorem coset_abs {l : Ladder} (hl : l.ok = true) {κ : ℕ} (h1 : 1 ≤ κ) (hκ : κ ≤ 60) {c : List ℕ}
    (hc : ∀ a ∈ c, a < 2 ^ 128) (coins : List (BitVec 64)) :
    ∀ k ∈ coset l κ c coins, |k| ≤ l.bound / 2 ^ κ + 2 := by
  simp only [coset, List.forall_mem_map, List.mem_range]
  intro i hi
  refine cosetRound_abs _ (by simpa [hi] using hc _ (List.getElem_mem hi)) h1 hκ ?_
  have hi' : i < (gauss l c.length coins).length := by simpa [gauss] using hi
  simpa [hi'] using gauss_abs hl _ coins _ (List.getElem_mem hi')

end Sylvanite.Sample
