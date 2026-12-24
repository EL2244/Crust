import ExactSeeds.Statement.Lines
/-! # A checker for the rank of a code off each small set of dealers

A vector that all columns outside a set annihilate lies in the span of a list of rows, at first the unit vectors. A row is
held as its values on the columns that are still to come, packed into one number with limbs of `w` bits. A column that
must vanish removes one row by elimination. The walk takes the dealers in order and branches on whether a dealer is in the
set. This file holds the checker and the lemmas on limbs. -/
noncomputable section
namespace ExactSeeds.Proof.Rank
open Classical Finset Common Matrix Lines

/-- The modulus `p q`, under which one elimination serves both primes. -/
abbrev N : ℕ := 8556405757
section Checker
variable (w : ℕ)
/-- Clears the lowest limb of each row with the pivot row, and drops this limb. -/
def sweep (a piv : ℕ) (k : List ℕ → Bool) (xs : List ℕ) : List ℕ → Bool :=
  List.rec k (fun x _ ih acc => Nat.rec (ih (Nat.shiftRight x w :: acc))
    (fun v _ => ih (Nat.add (Nat.mul a (Nat.shiftRight x w)) (Nat.mul (Nat.sub 8556405756 v) piv) :: acc))
    (Nat.mod (Nat.mod x (Nat.pow 2 w)) 8556405757)) xs
/-- Finds the first row whose lowest limb is not zero and takes it as the pivot, if this limb is a unit. -/
def scan (k : List ℕ → Bool) (xs : List ℕ) : List ℕ → Bool :=
  List.rec k (fun x xs ih acc => Nat.rec (ih (Nat.shiftRight x w :: acc))
    (fun v _ => Bool.rec false (sweep w (Nat.succ v) (Nat.shiftRight x w) k xs acc) (Nat.beq (Nat.gcd (Nat.succ v) 8556405757) 1))
    (Nat.mod (Nat.mod x (Nat.pow 2 w)) 8556405757)) xs
/-- Takes `t` columns in turn. -/
def scans (t : ℕ) (k : List ℕ → Bool) : List ℕ → Bool := Nat.rec k (fun _ ih xs => scan w ih xs []) t
/-- Drops `s` low bits of each row. -/
def skip (s : ℕ) (k : List ℕ → Bool) (xs : List ℕ) : List ℕ → Bool :=
  List.rec k (fun x _ ih acc => ih (Nat.shiftRight x s :: acc)) xs
/-- Walks the dealers in order. A dealer outside the set gives its `t` columns, and at most `f` dealers give none. The walk
succeeds once no row is left. -/
def walk (t n : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ xs => List.rec true (fun _ _ _ => false) xs)
    (fun _ ih f xs => List.rec true (fun _ _ _ => Bool.rec false
      (Nat.rec true (fun f' _ => skip (Nat.mul t w) (ih f') xs []) f) (scans w t (ih f) xs)) xs) n
/-- The number with the limbs `g 0, .., g (n - 1)`. -/
def pack (n : ℕ) : (ℕ → ℕ) → ℕ := Nat.rec (fun _ => 0) (fun _ ih g => g 0 + 2 ^ w * ih fun k => g (k + 1)) n
end Checker

/-- Limb `k` of a number. -/
def limb (w x k : ℕ) : ℕ := x / (2 ^ w) ^ k % 2 ^ w
variable {w : ℕ}
theorem limb_zero (x : ℕ) : limb w x 0 = x % 2 ^ w := by simp [limb]
theorem limb_succ (x k : ℕ) : limb w x (k + 1) = limb w (x / 2 ^ w) k := by
  rw [limb, limb, Nat.div_div_eq_div_mul, pow_succ']
theorem limb_shift (x t k : ℕ) : limb w (x / 2 ^ (t * w)) k = limb w x (t + k) := by
  rw [limb, limb, Nat.div_div_eq_div_mul, pow_add, mul_comm t w, pow_mul]
theorem limb_add_mul {r : ℕ} (hr : r < 2 ^ w) (y : ℕ) : limb w (r + 2 ^ w * y) 0 = r ∧ ∀ k, limb w (r + 2 ^ w * y) (k + 1) = limb w y k := by
  refine ⟨by rw [limb_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr], fun k => ?_⟩
  rw [limb_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hr, zero_add]
/-- A combination of two rows acts limb by limb if no limb overflows. -/
theorem limb_comb {B a c : ℕ} (h : (a + c) * B < 2 ^ w) (k : ℕ) : ∀ x y, (∀ i, limb w x i ≤ B) → (∀ i, limb w y i ≤ B) →
    limb w (a * x + c * y) k = a * limb w x k + c * limb w y k := by
  have key : ∀ x y, (∀ i, limb w x i ≤ B) → (∀ i, limb w y i ≤ B) → a * (x % 2 ^ w) + c * (y % 2 ^ w) < 2 ^ w ∧
      a * x + c * y = a * (x % 2 ^ w) + c * (y % 2 ^ w) + 2 ^ w * (a * (x / 2 ^ w) + c * (y / 2 ^ w)) := fun x y hx hy => by
    have h1 := hx 0; have h2 := hy 0
    rw [limb_zero] at h1 h2
    refine ⟨lt_of_le_of_lt ?_ h, ?_⟩
    · rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    · conv_lhs => rw [← Nat.mod_add_div x (2 ^ w), ← Nat.mod_add_div y (2 ^ w)]
      ring
  induction k with
  | zero => intro x y hx hy; rw [(key x y hx hy).2, (limb_add_mul (key x y hx hy).1 _).1, limb_zero, limb_zero]
  | succ k ih =>
    intro x y hx hy
    rw [(key x y hx hy).2, (limb_add_mul (key x y hx hy).1 _).2, limb_succ x, limb_succ y]
    exact ih _ _ (fun i => limb_succ x i ▸ hx _) (fun i => limb_succ y i ▸ hy _)
theorem limb_pack (n : ℕ) : ∀ (g : ℕ → ℕ), (∀ k, g k < 2 ^ w) → ∀ k, limb w (pack w n g) k = if k < n then g k else 0 := by
  induction n with
  | zero => intro g _ k; simp [pack, limb]
  | succ n ih =>
    intro g hg k
    have e : pack w (n + 1) g = g 0 + 2 ^ w * pack w n fun k => g (k + 1) := rfl
    rw [e]
    cases k with
    | zero => rw [(limb_add_mul (hg 0) _).1]; simp
    | succ k => rw [(limb_add_mul (hg 0) _).2, ih _ fun k => hg _]; simp

/-! ## The equations of the checker -/
variable {a piv x s t n f : ℕ} {k : List ℕ → Bool} {xs acc : List ℕ}
theorem sweep_cons (h : sweep w a piv k (x :: xs) acc = true) :
    (x % 2 ^ w % N = 0 ∧ sweep w a piv k xs (x / 2 ^ w :: acc) = true) ∨
      sweep w a piv k xs ((a * (x / 2 ^ w) + (N - x % 2 ^ w % N) * piv) :: acc) = true := by
  have e : sweep w a piv k (x :: xs) acc = Nat.rec (sweep w a piv k xs (x >>> w :: acc))
    (fun v _ => sweep w a piv k xs ((a * (x >>> w) + (8556405756 - v) * piv) :: acc)) (x % 2 ^ w % N) := rfl
  rw [e, Nat.shiftRight_eq_div_pow] at h
  generalize x % 2 ^ w % N = v at h
  cases v with
  | zero => exact .inl ⟨rfl, h⟩
  | succ v => exact .inr (by rw [show N - (v + 1) = 8556405756 - v by simp [N]]; exact h)
theorem scan_cons (h : scan w k (x :: xs) acc = true) :
    (x % 2 ^ w % N = 0 ∧ scan w k xs (x / 2 ^ w :: acc) = true) ∨
      (Nat.gcd (x % 2 ^ w % N) N = 1 ∧ sweep w (x % 2 ^ w % N) (x / 2 ^ w) k xs acc = true) := by
  have e : scan w k (x :: xs) acc = Nat.rec (scan w k xs (x >>> w :: acc))
    (fun v _ => Bool.rec false (sweep w (v + 1) (x >>> w) k xs acc) (Nat.beq (Nat.gcd (v + 1) N) 1)) (x % 2 ^ w % N) := rfl
  rw [e, Nat.shiftRight_eq_div_pow] at h
  generalize x % 2 ^ w % N = v at h
  cases v with
  | zero => exact .inl ⟨rfl, h⟩
  | succ v =>
    right
    cases hb : Nat.beq (Nat.gcd (v + 1) N) 1 with
    | false => simp only [hb] at h; exact absurd h (by simp)
    | true => simp only [hb] at h; exact ⟨Nat.eq_of_beq_eq_true hb, h⟩
theorem skip_cons : skip s k (x :: xs) acc = skip s k xs (x / 2 ^ s :: acc) := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl
theorem scans_succ : scans w (t + 1) k xs = scan w (scans w t k) xs [] := rfl
theorem walk_succ (h : walk w t (n + 1) f xs = true) : xs = [] ∨ (scans w t (walk w t n f) xs = true ∧
    ∀ f', f = f' + 1 → skip (t * w) (walk w t n f') xs [] = true) := by
  cases xs with
  | nil => exact .inl rfl
  | cons x xs =>
    right
    have e : walk w t (n + 1) f (x :: xs) = Bool.rec false (Nat.rec true
      (fun f' _ => skip (t * w) (walk w t n f') (x :: xs) []) f) (scans w t (walk w t n f) (x :: xs)) := rfl
    rw [e] at h
    cases hb : scans w t (walk w t n f) (x :: xs) with
    | false => simp only [hb] at h; exact absurd h (by simp)
    | true => simp only [hb] at h; exact ⟨rfl, fun f' hf => by subst hf; exact h⟩
theorem walk_zero (h : walk w t 0 f xs = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact absurd h (by rw [show walk w t 0 f (x :: xs) = false from rfl]; simp)
end ExactSeeds.Proof.Rank
