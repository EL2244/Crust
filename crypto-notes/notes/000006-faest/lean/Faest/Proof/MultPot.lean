import Faest.Proof.AvgReg
/-! A potential for "seven list entries are equal". -/
namespace Faest
namespace Mult

def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

theorem ch_zero (n : Nat) : ch n 0 = 1 := by cases n <;> rfl

theorem ch_pos : ∀ {n k : Nat}, k ≤ n → 1 ≤ ch n k
  | n, 0, _ => by rw [ch_zero]; exact Nat.le_refl _
  | n + 1, k + 1, h => by
    have := ch_pos (n := n) (k := k) (by omega)
    simp only [ch]; omega

variable {α β : Type} [Enum α] [DecidableEq α]

noncomputable def psi (j : Nat) (l : List α) : Rat := lsum Enum.elems fun v => (ch (l.count v) j : Rat)

theorem psi_nonneg (j : Nat) (l : List α) : 0 ≤ psi j l := lsum_nonneg fun _ _ => Rat.natCast_nonneg

theorem lsum_pick (w : α) (f : α → Rat) : lsum Enum.elems (fun v => ind (w = v) * f v) = f w := by
  have : ∀ v, ind (w = v) * f v = ind (v = w) * f w := fun v => by
    by_cases h : v = w
    · subst h; rfl
    · rw [ind_false h, ind_false (Ne.symm h)]; simp
  simp only [this]
  rw [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup]
  simp [Enum.complete, ind_true]

theorem psi_cons (j : Nat) (w : α) (l : List α) :
    psi (j + 1) (w :: l) = psi (j + 1) l + ch (l.count w) j := by
  unfold psi
  rw [← lsum_pick w fun v => (ch (l.count v) j : Rat), ← lsum_add]
  refine lsum_congr fun v _ => ?_
  by_cases h : w = v
  · subst h; rw [ind_true rfl, List.count_cons_self]; simp only [ch]; push_cast; grind
  · rw [ind_false h, List.count_cons_of_ne h]; grind

theorem psi_nil (j : Nat) : psi (j + 1) ([] : List α) = 0 := by
  unfold psi; simp [ch, lsum_zero]

theorem psi_one (l : List α) : psi 1 l = l.length := by
  induction l with
  | nil => exact psi_nil 0
  | cons a l ih => rw [psi_cons, ih, ch_zero]; simp

/-- `G j` bounds the expected number of equal `(j+1)`-subsets after `r` more entries. -/
noncomputable def G (ρ : Rat) : Nat → List α → Nat → Rat
  | 0, l, r => l.length + r
  | j + 1, l, r => psi (j + 2) l + r * ρ * G ρ j l r

variable {ρ : Rat}

theorem psi_le_G (h : 0 ≤ ρ) : ∀ (j : Nat) (l : List α) (r : Nat), psi (j + 1) l ≤ G ρ j l r
  | 0, l, r => by
    have : (0 : Rat) ≤ r := Rat.natCast_nonneg
    rw [psi_one]; simp only [G]; grind
  | j + 1, l, r => by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := r)) h)
      (Rat.le_trans (psi_nonneg _ l) (psi_le_G h j l r))
    simp only [G]; grind

theorem G_nonneg (h : 0 ≤ ρ) (j : Nat) (l : List α) (r : Nat) : 0 ≤ G ρ j l r :=
  Rat.le_trans (psi_nonneg _ l) (psi_le_G h j l r)

theorem one_le_G (h : 0 ≤ ρ) {j : Nat} {l : List α} {v : α} (hv : j + 1 ≤ l.count v) (r : Nat) :
    1 ≤ G ρ j l r := by
  refine Rat.le_trans ?_ (psi_le_G h j l r)
  refine Rat.le_trans ?_ (le_lsum_of_mem (f := fun v => (ch (l.count v) (j + 1) : Rat))
    (fun _ _ => Rat.natCast_nonneg) (Enum.complete v))
  exact Rat.natCast_le_natCast.2 (ch_pos hv)

theorem G_nil (j r : Nat) : G ρ j ([] : List α) r = (r : Rat) ^ (j + 1) * ρ ^ j := by
  induction j with
  | zero => simp [G, Rat.pow_succ]
  | succ j ih => simp only [G, ih, psi_nil, Rat.pow_succ]; grind

theorem G_step [Enum β] [Nonempty β] (h : 0 ≤ ρ) (f : β → α) (hf : ∀ v, avg (fun b => ind (f b = v)) ≤ ρ)
    (l : List α) (r : Nat) : ∀ j, avg (fun b => G ρ j (f b :: l) r) ≤ G ρ j l (r + 1)
  | 0 => by simp only [G, List.length_cons, avg_const]; push_cast; grind
  | j + 1 => by
    have ih := Rat.mul_le_mul_of_nonneg_left (G_step h f hf l r j)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := r)) h)
    have h1 : avg (fun b => (ch (l.count (f b)) (j + 1) : Rat)) ≤ ρ * psi (j + 1) l := by
      simp only [← fun b => lsum_pick (f b) fun v => (ch (l.count v) (j + 1) : Rat)]
      rw [avg_lsum, psi, ← lsum_mul_left]
      refine lsum_mono fun v _ => ?_
      rw [avg_mul_right]
      exact Rat.mul_le_mul_of_nonneg_right (hf v) Rat.natCast_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_left (psi_le_G h j l (r + 1)) h
    simp only [G, psi_cons, avg_add, avg_const, avg_mul_left]
    push_cast
    grind

end Mult
end Faest
