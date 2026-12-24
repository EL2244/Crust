import Model.Sign.SBase
set_option linter.unusedSectionVars false
namespace Sig.Circ
open Lean.Grind

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def bit (b : Bool) : R := iv (b = true)

@[simp] theorem bit_true : (bit true : R) = 1 := by simp [bit, iv]
@[simp] theorem bit_false : (bit false : R) = 0 := by simp [bit, iv]

theorem iv_pos {p : Prop} [Decidable p] (h : p) : (iv p : R) = 1 := by simp [iv, h]
theorem iv_neg {p : Prop} [Decidable p] (h : ¬ p) : (iv p : R) = 0 := by simp [iv, h]
theorem iv_congr {p p' : Prop} [Decidable p] [Decidable p'] (h : p ↔ p') :
    (iv p : R) = iv p' := by
  by_cases hp : p
  · rw [iv_pos hp, iv_pos (h.1 hp)]
  · rw [iv_neg hp, iv_neg (fun h' => hp (h.2 h'))]

theorem intCast_iv (p : Prop) [Decidable p] : (((iv p : Int) : Int) : R) = iv p := by
  by_cases hp : p
  · rw [iv_pos (R := R) hp, iv_pos (R := Int) hp]; exact Ring.intCast_one
  · rw [iv_neg (R := R) hp, iv_neg (R := Int) hp]; exact Ring.intCast_zero

theorem natCast_toNat (b : Bool) : ((b.toNat : Nat) : R) = bit b := by
  cases b
  · rw [bit_false]; exact Semiring.natCast_zero
  · rw [bit_true]; exact Semiring.natCast_one

theorem natCast_iv (p : Prop) [Decidable p] : (((iv p : Nat) : Nat) : R) = iv p := by
  by_cases hp : p
  · rw [iv_pos (R := R) hp]; simp only [iv, hp, if_true]; exact Semiring.natCast_one
  · rw [iv_neg (R := R) hp]; simp only [iv, hp, if_false]; exact Semiring.natCast_zero

theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : R) = 2 ^ n := by
  rw [Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 2]

theorem natCast_sumTo (n : Nat) (f : Nat → Nat) :
    ((sumTo n f : Nat) : R) = sumTo n (fun i => ((f i : Nat) : R)) := by
  induction n with
  | zero => exact Semiring.natCast_zero
  | succ n ih => rw [sumTo_succ, ← ih]; exact Semiring.natCast_add _ _

theorem exists_bits (β : Nat → R) (n : Nat) (h : ∀ j, j < n → β j = 0 ∨ β j = 1) :
    ∃ b : Nat → Bool, ∀ j, j < n → β j = bit (b j) := by
  classical
  refine ⟨fun j => decide (β j = 1), fun j hj => ?_⟩
  by_cases e : β j = 1
  · simp [e]
  · rcases h j hj with h0 | h1
    · simp only [e, decide_false, bit_false]; exact h0
    · exact absurd h1 e

end ring

/-- specs/moulin-majority-bytes.md, section 4.2: A number is ∑_j 2^j b_j over its bits, low bit first.  The number, in the naturals. -/
def numN (b : Nat → Bool) (n : Nat) : Nat := sumTo n (fun j => 2 ^ j * (b j).toNat)

def numR {R : Type _} [CommRing R] (β : Nat → R) (n : Nat) : R := sumTo n (fun j => 2 ^ j * β j)

/-- The bits from place k on. -/
def drop {α : Type _} (k : Nat) (b : Nat → α) : Nat → α := fun j => b (k + j)

theorem numN_zero (b : Nat → Bool) : numN b 0 = 0 := rfl
theorem numN_succ (b : Nat → Bool) (n : Nat) :
    numN b (n + 1) = numN b n + 2 ^ n * (b n).toNat := rfl

theorem numN_lt (b : Nat → Bool) (n : Nat) : numN b n < 2 ^ n := by
  induction n with
  | zero => simp [numN_zero]
  | succ n ih => rw [numN_succ, Nat.pow_succ]; cases b n <;> simp <;> omega

theorem numN_congr {b b' : Nat → Bool} {n : Nat} (h : ∀ j, j < n → b j = b' j) :
    numN b n = numN b' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numN_succ, numN_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem numN_split (b : Nat → Bool) (a c : Nat) :
    numN b (a + c) = numN b a + 2 ^ a * numN (drop a b) c := by
  induction c with
  | zero => simp [numN_zero]
  | succ c ih =>
    rw [← Nat.add_assoc, numN_succ, numN_succ, ih, Nat.mul_add, Nat.pow_add, Nat.mul_assoc,
      Nat.add_assoc]; rfl

theorem numN_testBit (x n : Nat) : numN (fun j => x.testBit j) n = x % 2 ^ n := by
  induction n with
  | zero => simp [numN_zero, Nat.mod_one]
  | succ n ih =>
    rw [numN_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have : x / 2 ^ n % 2 = 0 ∨ x / 2 ^ n % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]

theorem testBit_numN (b : Nat → Bool) (n j : Nat) (hj : j < n) : (numN b n).testBit j = b j := by
  obtain ⟨c, rfl⟩ : ∃ c, n = j + (c + 1) := ⟨n - j - 1, by omega⟩
  have h1 : numN (drop j b) (c + 1) = (b j).toNat + 2 * numN (drop 1 (drop j b)) c := by
    rw [Nat.add_comm c 1, numN_split]; simp [numN_succ, numN_zero, drop]
  rw [numN_split, h1, Nat.testBit_eq_decide_div_mod_eq,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt (numN_lt b j)]
  cases b j <;> simp <;> omega

theorem numN_inj {b b' : Nat → Bool} {n : Nat} (h : numN b n = numN b' n) :
    ∀ j, j < n → b j = b' j := fun j hj => by
  rw [← testBit_numN b n j hj, h, testBit_numN b' n j hj]

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem numR_bits {β : Nat → R} {b : Nat → Bool} {n : Nat} (h : ∀ j, j < n → β j = bit (b j)) :
    numR β n = ((numN b n : Nat) : R) := by
  unfold numR numN
  rw [natCast_sumTo]
  exact sumTo_congr (fun j hj => by
    rw [Semiring.natCast_mul, natCast_two_pow, natCast_toNat, h j hj])

def setBit (b : Nat → Bool) (n : Nat) (v : Bool) : Nat → Bool := fun j => if j = n then v else b j

def sumBits : Nat → ((Nat → Bool) → R) → R
  | 0, F => F (fun _ => false)
  | n + 1, F => sumBits n (fun b => F (setBit b n false)) + sumBits n (fun b => F (setBit b n true))

theorem sumBits_eq (n : Nat) (F : (Nat → Bool) → R) :
    sumBits n F = sumTo (2 ^ n) (fun x => F (fun j => x.testBit j)) := by
  induction n generalizing F with
  | zero =>
    show F _ = sumTo 0 _ + F _
    rw [sumTo_zero, show (fun j => (0 : Nat).testBit j) = fun _ => false from
      funext (fun j => Nat.zero_testBit j)]
    grind
  | succ n ih =>
    show sumBits n _ + sumBits n _ = _
    rw [ih, ih, Nat.pow_succ, Nat.mul_two, sumTo_split]
    congr 1
    · refine sumTo_congr (fun x hx => ?_)
      congr 1; funext j; unfold setBit
      split
      · next e => rw [e, Nat.testBit_lt_two_pow hx]
      · rfl
    · refine sumTo_congr (fun x hx => ?_)
      congr 1; funext j; unfold setBit
      split
      · next e => rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; rfl
      · next e =>
        show x.testBit j = _
        rcases Nat.lt_or_gt_of_ne e with h | h
        · rw [Nat.testBit_two_pow_add_gt h]
        · have h1 : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h
          rw [Nat.testBit_lt_two_pow (x := x) (by rw [Nat.pow_succ] at h1; omega),
            Nat.testBit_lt_two_pow (x := 2 ^ n + x) (by rw [Nat.pow_succ] at h1; omega)]

def readNums : List Nat → (Nat → Bool) → List Nat
  | [], _ => []
  | w :: ws, b => numN b w :: readNums ws (drop w b)

def sumNums : List Nat → (List Nat → R) → R
  | [], F => F []
  | w :: ws, F => sumTo (2 ^ w) (fun x => sumNums ws (fun l => F (x :: l)))

theorem uniform_numbers (ws : List Nat) (F : List Nat → R) :
    sumBits ws.sum (fun b => F (readNums ws b)) = sumNums ws F := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    show _ = sumTo (2 ^ w) (fun x => sumNums ws (fun l => F (x :: l)))
    rw [List.sum_cons, sumBits_eq, Nat.pow_add, Nat.mul_comm, sumTo_mul_index, sumTo_comm]
    refine sumTo_congr (fun lo hlo => ?_)
    rw [← ih, sumBits_eq]
    refine sumTo_congr (fun hi _ => ?_)
    show F (numN _ w :: readNums ws _) = _
    have e1 : numN (fun j => (hi * 2 ^ w + lo).testBit j) w = lo := by
      rw [numN_testBit, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
    have e2 : drop w (fun j => (hi * 2 ^ w + lo).testBit j) = fun j => hi.testBit j := by
      funext j
      show (hi * 2 ^ w + lo).testBit (w + j) = _
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlo, if_neg (by omega),
        Nat.add_sub_cancel_left]
    rw [e1, e2]

end ring

def tbOpen (x r : Int) : Int := (x + r) % 𝐏

def testBitVal (x cap r : Int) : Int :=
  iv (r < tbOpen x r + 1) - iv (r < (tbOpen x r - cap) % 𝐏) + iv (tbOpen x r < cap)

theorem testBit_eq (x cap r : Int) (hr : 0 ≤ r ∧ r < 𝐏) (hc : 0 ≤ cap ∧ cap < 𝐏) :
    testBitVal x cap r = iv (x % 𝐏 ≤ cap) := by
  unfold testBitVal tbOpen iv
  split <;> split <;> split <;> split <;> omega

theorem caps_in_range (p : ParamSet) (h : Listed p) :
    (0 ≤ p.cap0 ∧ p.cap0 < 𝐏) ∧ (0 ≤ p.cap1 ∧ p.cap1 < 𝐏) := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

end Sig.Circ
