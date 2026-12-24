import Faest.Proof.AvgReg
/-! A random function has few preimages. -/
namespace Faest
variable {D B : Type} [Enum D] [Enum B] [Nonempty B]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem pow_add_ge {y ρ : Rat} (hy : 0 ≤ y) (hρ : 0 ≤ ρ) (n : Nat) :
    y ^ (n + 1) + ((n : Rat) + 1) * ρ * y ^ n ≤ (y + ρ) ^ (n + 1) := by
  induction n with
  | zero => simp [Rat.pow_succ]
  | succ n ih =>
    have h1 : 0 ≤ y + ρ := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ y ^ n := Rat.pow_nonneg hy
    have h4 : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h5 : 0 ≤ ((n : Rat) + 1) * ρ * y ^ n * ρ :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hρ) h3) hρ
    rw [Rat.pow_succ (y + ρ) (n + 1)]
    simp only [Rat.pow_succ] at *
    push_cast
    grind

/-- If each value satisfies `p` with probability at most `ρ`, then at least `n` of the distinct
points `pts` satisfy it with probability at most `(|pts| ρ)^n / n!`. -/
theorem avg_ind_count_ge (p : B → Bool) {ρ : Rat} (h0 : 0 ≤ ρ) (hp : avg (fun b => ind (p b = true)) ≤ ρ)
    (pts : List D) (hn : pts.Nodup) (n : Nat) :
    avg (fun H : D → B => ind (n ≤ pts.countP fun x => p (H x))) ≤ (pts.length * ρ) ^ n / fact n := by
  induction pts generalizing n with
  | nil =>
    cases n with
    | zero => simp [fact, ind_true]; grind
    | succ n => simp [ind_false, Rat.pow_succ, Rat.div_def]
  | cons x l ih =>
    cases n with
    | zero => simp [fact, ind_true]; grind
    | succ n =>
      have ⟨hx, hl⟩ := List.nodup_cons.1 hn
      have hc : ∀ (H : D → B) b, (l.countP fun y => p (upd H x b y)) = l.countP fun y => p (H y) := by
        intro H b
        apply List.countP_congr
        intro y hy
        rw [upd_ne _ _ (by rintro rfl; exact hx hy)]
      have h1 : avg (fun H : D → B => ind (p (H x) = true ∧ n ≤ l.countP fun y => p (H y))) ≤
          ρ * avg fun H : D → B => ind (n ≤ l.countP fun y => p (H y)) := by
        rw [avg_upd x, ← avg_mul_left]
        refine avg_mono fun H => ?_
        simp only [hc, upd_same, ind_and, avg_mul_right]
        exact Rat.mul_le_mul_of_nonneg_right hp (ind_nonneg _)
      have h2 : avg (fun H : D → B => ind (n + 1 ≤ (x :: l).countP fun y => p (H y))) ≤
          avg (fun H : D → B => ind (n + 1 ≤ l.countP fun y => p (H y))) +
          avg (fun H : D → B => ind (p (H x) = true ∧ n ≤ l.countP fun y => p (H y))) := by
        refine Rat.le_trans (avg_mono fun H => ind_mono ?_) (avg_ind_or_le _ _)
        rw [List.countP_cons]
        by_cases h : p (H x) <;> simp [h] <;> omega
      have i1 := ih hl (n + 1)
      have i2 := Rat.mul_le_mul_of_nonneg_left (ih hl n) h0
      have hy : 0 ≤ (l.length : Rat) * ρ := Rat.mul_nonneg Rat.natCast_nonneg h0
      have b := div_le_div_right' (c := fact (n + 1)) Rat.natCast_nonneg (pow_add_ge hy h0 n)
      have hf : (0 : Rat) < fact n := Rat.natCast_pos.2 (fact_pos n)
      have hn' : (0 : Rat) ≤ n := Rat.natCast_nonneg
      have e1 : ((x :: l).length : Rat) * ρ = l.length * ρ + ρ := by
        simp only [List.length_cons]; push_cast; grind
      have e2 : (fact (n + 1) : Rat) = (n + 1) * fact n := by simp only [fact]; push_cast; rfl
      have e3 : ((l.length * ρ) ^ (n + 1) + ((n : Rat) + 1) * ρ * (l.length * ρ) ^ n) / fact (n + 1) =
          (l.length * ρ) ^ (n + 1) / fact (n + 1) + ρ * ((l.length * ρ) ^ n / fact n) := by
        rw [e2]
        have : (n : Rat) + 1 ≠ 0 := by grind
        have : (fact n : Rat) ≠ 0 := by grind
        generalize (l.length * ρ : Rat) ^ (n + 1) = A
        generalize (l.length * ρ : Rat) ^ n = B
        grind
      rw [e1]; rw [e3] at b
      grind

end Faest
