import Graupel.Proof.HeadCoverTaylor
namespace Graupel.Proof.Head.Cov
open Finset Real

def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
def den : ℕ := 269008464244576439296487430240781559936797674464048369449369288339463701027356672
def odds (N M : ℕ) : ℕ := Nat.mul N (Nat.add 1266006266370498384856902454035294499056143656654982879391935609876093337600
  (Nat.mul M (Nat.add 311553881492987028891230633952827089351188614015320955289600000
  (Nat.mul M (Nat.add 5476491797854507526553918271959339525734400000000
  (Nat.mul M 20195608079973224835866426025390625))))))
def evens (M : ℕ) : ℕ := Nat.mul M (Nat.add 993012042074733884646886085776175791183718496348624156209373511680000
  (Nat.mul M (Nat.add 52365474737782534395571372455608417489854723522560000000
  (Nat.mul M 390506634061559174777942485790720000000000))))
def up (d : ℕ) : ℕ := force (Nat.mul d d) fun N => force (Nat.mul N N) fun M => Nat.sub (Nat.add den (odds N M)) (evens M)
def dist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
def gap (j v : ℕ) : ℕ := force (Nat.mod (Nat.mul j v) 2048) fun r => dist r 1024
def acc (j : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun r _ s => Nat.add (Nat.mul r.1 (force (gap j r.2) up)) s) rows
def size (j : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  force (Nat.mul 2 (acc j rows)) fun s => Nat.add (Nat.mul 100 (dist s (Nat.mul 1439 den))) den
def okAt (A B : List (ℕ × ℕ)) (num j : ℕ) : Bool :=
  Nat.ble (Nat.mul (size j A) (size j B)) (Nat.mul num (Nat.pow (Nat.mul 769 den) 2))
def run (A B : List (ℕ × ℕ)) (num lo n : ℕ) : Bool :=
  Nat.rec true (fun i b => force (Nat.add lo i) (okAt A B num) && b) n

theorem dist_cast (a b : ℕ) : (dist a b : ℝ) = |(a : ℝ) - b| := by
  show ((a - b + (b - a) : ℕ) : ℝ) = _
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by simpa using h)]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]
theorem den_pos : (0 : ℝ) < den := by norm_num [den]
theorem taylor_near (d : ℕ) (hd : d ≤ 1024) : |cos (π * d / 1024) -
    ∑ k ∈ range 8, (-1) ^ k * (355 * d / 115712 : ℝ) ^ (2 * k) / (2 * k).factorial| ≤ 1 / 10 ^ 5 := by
  have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (d : ℝ) ≤ 1024 := by exact_mod_cast hd
  have hy : (355 * d / 115712 : ℝ) ≤ 3.1416 := by linarith
  have t := cos_taylor 8 (355 * d / 115712) (by rw [abs_of_nonneg (by positivity)]; push_cast; linarith)
  have p : (355 * d / 115712 : ℝ) ^ (2 * 8) ≤ 3.1416 ^ (2 * 8) := pow_le_pow_left₀ (by positivity) hy _
  have c : |cos (π * d / 1024) - cos (355 * d / 115712)| ≤ 1 / 10 ^ 6 :=
    (abs_cos_sub_cos_le _ _).trans (abs_le.2 ⟨by nlinarith [pi_gt_d6], by nlinarith [pi_lt_d6]⟩)
  refine (abs_sub_le _ _ _).trans ((add_le_add c t).trans ?_)
  norm_num [Nat.factorial] at p ⊢; linarith
theorem up_near (d : ℕ) (hd : d ≤ 1024) : |up d / den - (2 - cos (π * d / 1024))| ≤ 1 / 10 ^ 5 := by
  have t := taylor_near d hd
  have e : ((den + odds (d * d) (d * d * (d * d)) : ℕ) : ℝ) - evens (d * d * (d * d)) =
      den * (2 - ∑ k ∈ range 8, (-1) ^ k * (355 * d / 115712 : ℝ) ^ (2 * k) / (2 * k).factorial) := by
    simp only [den, odds, evens, Nat.mul_eq, Nat.add_eq, sum_range_succ, sum_range_zero, Nat.factorial]
    push_cast; ring
  have le : evens (d * d * (d * d)) ≤ den + odds (d * d) (d * d * (d * d)) := by
    rw [← Nat.cast_le (α := ℝ), ← sub_nonneg, e]
    exact mul_nonneg den_pos.le (by linarith [(abs_le.1 t).1, cos_le_one (π * d / 1024)])
  have u : up d = den + odds (d * d) (d * d * (d * d)) - evens (d * d * (d * d)) := by
    simp only [up, force_eq]; rfl
  rw [u, Nat.cast_sub le, e, mul_div_cancel_left₀ _ den_pos.ne']
  convert t using 2; ring
theorem gap_le (j v : ℕ) : gap j v ≤ 1024 := by
  have : (j.mul v).mod 2048 < 2048 := Nat.mod_lt _ (by norm_num)
  simp only [gap, force_eq, dist, Nat.add_eq, Nat.sub_eq]; omega
theorem cos_gap (j v : ℕ) : cos (π * gap j v / 1024) = -cos (π * j / 1024 * v) := by
  have e : (j * v : ℝ) = 2048 * (j * v / 2048 : ℕ) + (j * v % 2048 : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
  have g : (gap j v : ℝ) = |((j * v % 2048 : ℕ) : ℝ) - 1024| := by
    rw [gap, force_eq, dist_cast]; rfl
  have a : π * |((j * v % 2048 : ℕ) : ℝ) - 1024| / 1024 = |π * (j * v % 2048 : ℕ) / 1024 - π| := by
    rw [← abs_of_pos pi_pos, ← abs_mul, ← abs_of_pos (show (0 : ℝ) < 1024 by norm_num), ← abs_div, abs_of_pos pi_pos,
      abs_of_pos (show (0 : ℝ) < 1024 by norm_num)]; congr 1; ring
  rw [g, a, cos_abs, cos_sub_pi, ← cos_add_nat_mul_two_pi _ (j * v / 2048)]
  congr 2; linear_combination (-π / 1024) * e
theorem acc_near (j : ℕ) (rows : List (ℕ × ℕ)) : |acc j rows / den - (2 * ((rows.map Prod.fst).sum : ℕ) +
    (rows.map fun r => r.1 * cos (π * j / 1024 * r.2)).sum)| ≤ ((rows.map Prod.fst).sum : ℕ) / 10 ^ 5 := by
  induction rows with
  | nil => simp [acc]
  | cons r l ih =>
    have u := up_near _ (gap_le j r.2)
    have e : acc j (r :: l) = r.1 * up (gap j r.2) + acc j l := by rw [← force_eq _ up]; rfl
    rw [cos_gap] at u
    simp only [e, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
    have w : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg _
    obtain ⟨u1, u2⟩ := abs_le.1 u; obtain ⟨i1, i2⟩ := abs_le.1 ih
    simp only [mul_div_assoc] at u1 u2 i1 i2
    exact abs_le.2 ⟨by nlinarith [mul_le_mul_of_nonneg_left u1 w], by nlinarith [mul_le_mul_of_nonneg_left u2 w]⟩
theorem part_le (j : ℕ) (rows : List (ℕ × ℕ)) (h : (rows.map Prod.fst).sum = 368) :
    |part rows (π * j / 1024)| * (100 * den) ≤ size j rows := by
  have a := acc_near j rows
  have s : (size j rows : ℝ) = 100 * |2 * (acc j rows : ℝ) - 1439 * den| + den := by
    simp only [size, force_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, dist_cast]; norm_num
  have p := den_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, acc j rows = c * den := ⟨_, (div_mul_cancel₀ _ p.ne').symm⟩
  rw [h, hc, mul_div_cancel_right₀ _ p.ne'] at a
  rw [s, hc, show 2 * (c * den) - 1439 * den = (2 * c - 1439) * den by ring, abs_mul, abs_of_pos p]
  have : |part rows (π * j / 1024)| ≤ |2 * c - 1439| + 1 / 100 := by
    obtain ⟨a1, a2⟩ := abs_le.1 a
    push_cast at a1 a2
    rw [part]; exact abs_le.2 ⟨by linarith [neg_abs_le (2 * c - 1439)], by linarith [le_abs_self (2 * c - 1439)]⟩
  nlinarith
theorem okAt_sound {num j : ℕ} (h : okAt rowsA rowsB num j = true) : |Rejection.unitTransform (π * j / 1024)| ≤ num / 10000 := by
  have h1 : (size j rowsA : ℝ) * size j rowsB ≤ num * (769 * den) ^ 2 := by
    simp only [okAt, Nat.ble_eq, Nat.mul_eq, Nat.pow_eq] at h
    generalize size j rowsA = a, size j rowsB = b, den = d at h ⊢
    exact_mod_cast h
  have h2 := (mul_le_mul (part_le j rowsA rfl) (part_le j rowsB rfl) (by have := den_pos; positivity)
    (Nat.cast_nonneg _)).trans h1
  have p := den_pos
  rw [psi_eq, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 769 ^ 2 by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
  generalize |part rowsA _| = a, |part rowsB _| = b, (den : ℝ) = d at h2 p ⊢
  exact le_of_mul_le_mul_right (by linarith) (pow_pos p 2)
theorem run_sound {A B num lo n} (h : run A B num lo n = true) : ∀ j, lo ≤ j → j < lo + n → okAt A B num j = true := by
  induction n with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    have e : (force (lo + n) (okAt A B num) && run A B num lo n) = true := h
    rw [force_eq, Bool.and_eq_true] at e
    intro j h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
    · exact ih e.2 j h1 h3
    · exact h3 ▸ e.1
end Graupel.Proof.Head.Cov
