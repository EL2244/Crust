set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

scoped notation "𝐏" => (16476570255361 : Int)
scoped notation "𝐏ₙ" => (16476570255361 : Nat)
scoped notation "𝐪" => (8380417 : Int)
scoped notation "𝐪ₙ" => (8380417 : Nat)
scoped notation "σ²" => (472433829120 : Int)
scoped notation "sixσ²" => (2834602974720 : Nat)
scoped notation "𝐉" => (2147483648 : Nat)
scoped notation "𝛀" => (13194139533312 : Nat)

/-- A parameter set: specs/moulin-signing.md, Table 2 (standard key) and Table 4 (lopsided key). -/
structure ParamSet where
  g1 : Int
  g2 : Int
  lam1 : Int
  lam2 : Int
  cap0 : Int
  cap1 : Int
  wlo : Int
  whi : Int

/-- specs/moulin-signing.md, Table 2, column small: the only set that majority Moulin uses. -/
def small : ParamSet := ⟨5, 20, 196608, 49152, 181888, 3184000000, 1341888974713, 10705314658420⟩
/-- specs/moulin-signing.md, Table 2, column large. -/
def large : ParamSet := ⟨6, 24, 163840, 40960, 181888, 3184000000, 1608560234020, 10207528307714⟩
/-- specs/moulin-signing.md, Table 4, up to 32 signers. -/
def lop32 : ParamSet := ⟨4, 20, 245760, 49152, 205062, 2441406250, 1101273326709, 11154463868027⟩
/-- specs/moulin-signing.md, Table 4, up to 128 signers. -/
def lop128 : ParamSet := ⟨5, 30, 196608, 32768, 250040, 3600000000, 1516013002906, 10380283139127⟩

def Listed (p : ParamSet) : Prop := p = small ∨ p = large ∨ p = lop32 ∨ p = lop128

/-- x mod± m, the centred residue of FIPS 204, in (-⌈m/2⌉, ⌊m/2⌋]. -/
def cmod (x m : Int) : Int := if x % m ≤ m / 2 then x % m else x % m - m

theorem cmod_P (x : Int) :
    -8238285127680 ≤ cmod x 𝐏 ∧ cmod x 𝐏 ≤ 8238285127680 ∧ (cmod x 𝐏 - x) % 𝐏 = 0 := by
  unfold cmod; split <;> omega

theorem cmod_q (x : Int) :
    -4190208 ≤ cmod x 𝐪 ∧ cmod x 𝐪 ≤ 4190208 ∧ (cmod x 𝐪 - x) % 𝐪 = 0 := by
  unfold cmod; split <;> omega

/-- The Iverson bracket [p] in any type with 0 and 1. -/
def iv {R : Type _} [OfNat R 0] [OfNat R 1] (p : Prop) [Decidable p] : R := if p then 1 else 0

/-- sumTo n f = f 0 + f 1 + … + f (n-1). -/
def sumTo {R : Type _} [Add R] [OfNat R 0] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

section sums
variable {R : Type _} [CommRing R]

theorem sumTo_zero (f : Nat → R) : sumTo 0 f = 0 := rfl
theorem sumTo_succ (n : Nat) (f : Nat → R) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_zero_fun (n : Nat) : sumTo n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih]; grind

theorem sumTo_eq_zero {n : Nat} {f : Nat → R} (h : ∀ i, i < n → f i = 0) : sumTo n f = 0 := by
  rw [sumTo_congr h, sumTo_zero_fun]

theorem sumTo_add (n : Nat) (f g : Nat → R) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp only [sumTo_zero]; grind
  | succ n ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_neg (n : Nat) (f : Nat → R) : sumTo n (fun i => - f i) = - sumTo n f := by
  induction n with
  | zero => simp only [sumTo_zero]; grind
  | succ n ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_sub (n : Nat) (f g : Nat → R) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => simp only [sumTo_zero]; grind
  | succ n ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp only [sumTo_zero]; grind
  | succ n ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_mul_right (n : Nat) (c : R) (f : Nat → R) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => simp only [sumTo_zero]; grind
  | succ n ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_comm (n m : Nat) (f : Nat → Nat → R) :
    sumTo n (fun i => sumTo m (fun j => f i j)) = sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumTo_zero, sumTo_zero_fun]
  | succ n ih => simp only [sumTo_succ, ih, sumTo_add]

theorem sumTo_split (a b : Nat) (f : Nat → R) :
    sumTo (a + b) f = sumTo a f + sumTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumTo_zero]; grind
  | succ b ih => rw [← Nat.add_assoc, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_succ' (n : Nat) (f : Nat → R) :
    sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [sumTo_succ, sumTo_zero]; grind
  | succ n ih => rw [sumTo_succ, ih, sumTo_succ]; grind

theorem sumTo_rev (n : Nat) (f : Nat → R) : sumTo n (fun i => f (n - 1 - i)) = sumTo n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ' n f, sumTo_succ, ← ih (fun i => f (i + 1))]
    have h : sumTo n (fun i => f (n + 1 - 1 - i)) = sumTo n (fun i => f (n - 1 - i + 1)) :=
      sumTo_congr (fun i hi => by congr 1; omega)
    rw [h, show n + 1 - 1 - n = 0 by omega]; grind

theorem sumTo_single (n k : Nat) (f : Nat → R) (hk : k < n)
    (h : ∀ i, i < n → i ≠ k → f i = 0) : sumTo n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ]
    by_cases e : k = n
    · subst e
      rw [sumTo_eq_zero (fun i hi => h i (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun i hi => h i (by omega)), h n (by omega) (by omega)]; grind

theorem sumTo_mul_index (a b : Nat) (f : Nat → R) :
    sumTo (a * b) f = sumTo a (fun i => sumTo b (fun j => f (i * b + j))) := by
  induction a with
  | zero => simp only [Nat.zero_mul, sumTo_zero]
  | succ a ih => rw [Nat.succ_mul, sumTo_split, ih, sumTo_succ]

attribute [local instance] Semiring.natCast Ring.intCast in
theorem sumTo_const (n : Nat) (c : R) : sumTo n (fun _ => c) = (n : R) * c := by
  induction n with
  | zero => rw [sumTo_zero, Semiring.natCast_zero]; grind
  | succ n ih => rw [sumTo_succ, ih, Semiring.natCast_succ]; grind

attribute [local instance] Semiring.natCast Ring.intCast in
theorem intCast_sumTo (n : Nat) (f : Nat → Int) :
    ((sumTo n f : Int) : R) = sumTo n (fun i => ((f i : Int) : R)) := by
  induction n with
  | zero => exact Ring.intCast_zero
  | succ n ih => rw [sumTo_succ, sumTo_succ, ← ih]; exact Ring.intCast_add _ _

theorem sumTo_shift_one (n : Nat) (f : Int → R) (hf : ∀ i, f (i + n) = f i) (k : Int) :
    sumTo n (fun i => f (i + (k + 1))) = sumTo n (fun i => f (i + k)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [sumTo_succ, sumTo_succ' n (fun i => f (i + k))]
    have h1 : sumTo n (fun i => f ((i : Int) + (k + 1))) = sumTo n (fun i => f (((i + 1 : Nat) : Int) + k)) :=
      sumTo_congr (fun i _ => by congr 1; omega)
    have h2 : f ((n : Int) + (k + 1)) = f (((0 : Nat) : Int) + k) := by
      rw [← hf (((0 : Nat) : Int) + k)]; congr 1; omega
    rw [h1, h2]; grind

theorem sumTo_shift (n : Nat) (f : Int → R) (hf : ∀ i, f (i + n) = f i) (k : Int) :
    sumTo n (fun i => f (i + k)) = sumTo n (fun i => f i) := by
  have pos : ∀ m : Nat, sumTo n (fun i => f (i + (m : Int))) = sumTo n (fun i => f i) := by
    intro m
    induction m with
    | zero => exact sumTo_congr (fun i _ => by congr 1)
    | succ m ih => rw [← ih, ← sumTo_shift_one n f hf m]; exact sumTo_congr (fun i _ => by congr 1)
  have neg : ∀ m : Nat, sumTo n (fun i => f (i + -(m : Int))) = sumTo n (fun i => f i) := by
    intro m
    induction m with
    | zero => exact sumTo_congr (fun i _ => by congr 1)
    | succ m ih =>
      rw [← ih, ← sumTo_shift_one n f hf (-((m + 1 : Nat) : Int))]
      exact sumTo_congr (fun i _ => by congr 1; omega)
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact pos m
  · exact neg m

theorem sumTo_reflect (n : Nat) (f : Int → R) (hf : ∀ i, f (i + n) = f i) (k : Int) :
    sumTo n (fun i => f (k - i)) = sumTo n (fun i => f i) := by
  rw [← sumTo_shift n f hf (k - n + 1), ← sumTo_rev n (fun i => f (i + (k - n + 1)))]
  exact sumTo_congr (fun i hi => by congr 1; omega)

end sums

section ordered
variable {R : Type _} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R]
  [OrderedRing R]

theorem sumTo_le {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    exact OrderedAdd.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumTo_nonneg {n : Nat} {f : Nat → R} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  have := sumTo_le (f := fun _ => (0 : R)) (g := f) h
  rwa [sumTo_zero_fun] at this

end ordered

theorem sumTo_emod {n : Nat} {f g : Nat → Int} {m : Int} (h : ∀ i, i < n → f i % m = g i % m) :
    sumTo n f % m = sumTo n g % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, Int.add_emod, ih (fun i hi => h i (by omega)), h n (by omega),
      ← Int.add_emod]

theorem sumTo_abs_le {n : Nat} {f : Nat → Int} {b : Int} (h : ∀ i, i < n → -b ≤ f i ∧ f i ≤ b) :
    -(n * b) ≤ sumTo n f ∧ sumTo n f ≤ n * b := by
  induction n with
  | zero => simp [sumTo_zero]
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [sumTo_succ, Int.natCast_succ, Int.add_mul]; omega

end Sig
