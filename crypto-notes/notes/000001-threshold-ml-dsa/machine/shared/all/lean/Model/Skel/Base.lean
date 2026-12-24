import Base.Prog
set_option autoImplicit true
namespace Skel

theorem inv_one' : (1 : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (by simp)

theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc)
    (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1))

theorem pow_le_pow_left {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le_mul' (pow_le_pow_left ha h n) h (Rat.pow_nonneg ha) ha

theorem pow_lt_pow_left {a b : Rat} (ha : 0 ≤ a) (h : a < b) : ∀ n : Nat, a ^ (n+1) < b ^ (n+1)
  | 0 => by simpa [Rat.pow_succ, Rat.pow_zero] using h
  | n + 1 => by
    have ih := pow_lt_pow_left ha h n
    have hb : 0 < b := by grind
    have h1 : a ^ (n+1) * a ≤ a ^ (n+1) * b :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) (Rat.pow_nonneg ha)
    have h2 : a ^ (n+1) * b < b ^ (n+1) * b := Rat.mul_lt_mul_of_pos_right ih hb
    rw [Rat.pow_succ a (n+1), Rat.pow_succ b (n+1)]
    grind

theorem le_of_pow_le_pow {a b : Rat} (n : Nat) (hb : 0 ≤ b) (h : a ^ (n+1) ≤ b ^ (n+1)) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have : b < a := Rat.not_le.mp hn
  have := pow_lt_pow_left hb this n
  grind

theorem mul_pow' (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, mul_pow' a b n]; grind

theorem pow_add' (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, pow_add' a m n]; grind

theorem pow_mul' (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add', pow_mul' a m n, Rat.pow_succ]

theorem one_pow' : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by rw [Rat.pow_succ, one_pow' n]; simp

theorem zero_pow' (n : Nat) : (0 : Rat) ^ (n+1) = 0 := by rw [Rat.pow_succ]; simp

theorem one_le_pow {a : Rat} (h : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n := by
  have := pow_le_pow_left (a := 1) (by decide) h n
  rwa [one_pow'] at this

theorem pow_le_pow_right {a : Rat} (h : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add']
  have h0 : 0 ≤ a ^ m := Rat.pow_nonneg (by grind)
  have := Rat.mul_le_mul_of_nonneg_left (one_le_pow h k) h0
  simpa using this

theorem pow_ne_zero' {a : Rat} (h : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by
    rw [Rat.pow_succ]; intro h'
    rcases Rat.mul_eq_zero.mp h' with h1 | h1
    · exact pow_ne_zero' h n h1
    · exact h h1

theorem test_one {α : Type} : Test (fun _ : α => (1 : Rat)) :=
  fun _ => ⟨zero_le_one', Rat.le_refl⟩
namespace Dist
variable {α β γ : Type}

theorem Eqv.trans {a b c : Dist α} (h : Eqv a b) (h' : Eqv b c) : Eqv a c :=
  fun f => (h f).trans (h' f)

theorem mass_nonneg (d : Dist α) : 0 ≤ d.mass := d.E_nonneg (fun _ => by decide)

theorem E_test_nonneg (d : Dist α) {g : α → Rat} (hg : Test g) : 0 ≤ d.E g :=
  d.E_nonneg (fun x => (hg x).1)

def restrict (d : Dist α) (p : α → Bool) : Dist α :=
  d.bind (fun x => if p x then pure x else zero)

@[simp] theorem E_restrict (d : Dist α) (p : α → Bool) (f : α → Rat) :
    (d.restrict p).E f = d.E (fun x => if p x then f x else 0) := by
  simp only [restrict, E_bind]
  exact d.E_congr (fun x => by cases p x <;> simp)

theorem pmf_nonneg [DecidableEq α] (d : Dist α) (x : α) : 0 ≤ d.pmf x :=
  d.E_nonneg (fun y => by split <;> decide)

theorem E_le_lsum_of_cover {ι : Type} (d : Dist α) (u : List ι) {g : α → Rat}
    {h : ι → α → Rat} (hc : ∀ x, d.Supp x → g x ≤ lsum u (fun i => h i x)) :
    d.E g ≤ lsum u (fun i => d.E (h i)) := by
  rw [← E_lsum]; exact E_mono_supp hc

end Dist
end Skel
