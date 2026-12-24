import Model.Sign.CircBits
set_option linter.unusedSectionVars false
namespace Sig.Circ
open Lean.Grind

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def pairProd (β : Nat → R) (i : Nat) : R := β (2 * i + 1) * β (2 * i)

def digitFn (g : Nat → R) (β : Nat → R) (i : Nat) : R :=
  g 0 + (g 1 - g 0) * β (2 * i) + (g 2 - g 0) * β (2 * i + 1) + (g 0 - g 1 - g 2 + g 3) * pairProd β i

def digit (b : Nat → Bool) (i : Nat) : Nat := (b (2 * i)).toNat + 2 * (b (2 * i + 1)).toNat

theorem digitFn_bits (g : Nat → R) {β : Nat → R} {b : Nat → Bool} {i : Nat}
    (h0 : β (2 * i) = bit (b (2 * i))) (h1 : β (2 * i + 1) = bit (b (2 * i + 1))) :
    digitFn g β i = g (digit b i) := by
  unfold digitFn pairProd digit
  rw [h0, h1]
  cases b (2 * i) <;> cases b (2 * i + 1) <;> simp <;> grind

structure Segs (R : Type _) where
  n : Nat
  lt : Nat → R
  eq : Nat → R

def bdDigit (bd i : Nat) : Nat := bd / 4 ^ i % 4

def Segs.init (β : Nat → R) (bd n : Nat) : Segs R where
  n := n
  lt k := digitFn (fun x => iv (x < bdDigit bd (n - 1 - k))) β (n - 1 - k)
  eq k := digitFn (fun x => iv (x = bdDigit bd (n - 1 - k))) β (n - 1 - k)

def Segs.step (junk : R) (s : Segs R) : Segs R where
  n := (s.n + 1) / 2
  lt j := if j < s.n / 2 then s.lt (2 * j) + s.eq (2 * j) * s.lt (2 * j + 1) else s.lt (s.n - 1)
  eq j := if j < s.n / 2 then (if 2 * j + 2 = s.n then junk else s.eq (2 * j) * s.eq (2 * j + 1))
    else s.eq (s.n - 1)

def Segs.steps (junk : Nat → R) (s : Segs R) : Nat → Segs R
  | 0 => s
  | t + 1 => (s.steps junk t).step (junk t)

def Segs.valFrom (s : Segs R) : Nat → Nat → R
  | _, 0 => 0
  | k, m + 1 => s.lt k + s.eq k * s.valFrom (k + 1) m

def Segs.val (s : Segs R) : R := s.valFrom 0 s.n

theorem Segs.valFrom_step (junk : R) (s : Segs R) (m j : Nat) (h : 2 * j + m = s.n) :
    (s.step junk).valFrom j ((m + 1) / 2) = s.valFrom (2 * j) m := by
  induction m using Nat.strongRecOn generalizing j with
  | _ m ih =>
    match m, h with
    | 0, _ => rfl
    | 1, h =>
      have e : ¬ j < s.n / 2 := by omega
      have e' : s.n - 1 = 2 * j := by omega
      show (s.step junk).lt j + (s.step junk).eq j * 0 = s.lt (2 * j) + s.eq (2 * j) * 0
      simp only [Segs.step, e, if_false, e']
    | m + 2, h =>
      have e : j < s.n / 2 := by omega
      have hm : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have := ih m (by omega) (j + 1) (by omega)
      rw [hm]
      show (s.step junk).lt j + (s.step junk).eq j * (s.step junk).valFrom (j + 1) ((m + 1) / 2) =
        s.lt (2 * j) + s.eq (2 * j) * (s.lt (2 * j + 1) + s.eq (2 * j + 1) * s.valFrom (2 * j + 1 + 1) m)
      rw [this, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      simp only [Segs.step, e, if_true]
      split
      · next e2 =>
        have : m = 0 := by omega
        subst this
        simp only [Segs.valFrom]; grind
      · grind

theorem Segs.val_step (junk : R) (s : Segs R) : (s.step junk).val = s.val := by
  have := s.valFrom_step junk s.n 0 (by omega)
  simpa [Segs.val, Segs.step] using this

theorem Segs.val_steps (junk : Nat → R) (s : Segs R) (t : Nat) : (s.steps junk t).val = s.val := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← ih]; exact Segs.val_step _ _

def segCount (n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => (segCount n t + 1) / 2

theorem Segs.steps_n (junk : Nat → R) (s : Segs R) (t : Nat) : (s.steps junk t).n = segCount s.n t := by
  induction t with
  | zero => rfl
  | succ t ih => show ((s.steps junk t).n + 1) / 2 = _; rw [ih]; rfl

theorem segCount_one (n t : Nat) (h0 : 1 ≤ n) (h : n ≤ 2 ^ t) : segCount n t = 1 := by
  have aux : ∀ u v, u + v = t → 1 ≤ segCount n u ∧ segCount n u ≤ 2 ^ v := by
    intro u
    induction u with
    | zero => intro v e; rw [Nat.zero_add] at e; subst e; exact ⟨h0, h⟩
    | succ u ih =>
      intro v e
      have := ih (v + 1) (by omega)
      rw [Nat.pow_succ] at this
      show 1 ≤ (segCount n u + 1) / 2 ∧ (segCount n u + 1) / 2 ≤ _
      omega
  have := aux t 0 rfl
  omega

theorem numN_digit (b : Nat → Bool) (m : Nat) :
    numN b (2 * (m + 1)) = numN b (2 * m) + 4 ^ m * digit b m := by
  have e : (4 : Nat) ^ m = 2 ^ (2 * m) := by rw [Nat.pow_mul]
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, numN_succ, numN_succ, e, digit, Nat.pow_succ,
    Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem digit_lt (b : Nat → Bool) (i : Nat) : digit b i < 4 := by
  unfold digit; cases b (2 * i) <;> cases b (2 * i + 1) <;> decide

theorem lex_lt {W x y a d : Nat} (hx : x < W) (hy : y < W) (ha : a < 4) (hd : d < 4) :
    x + W * a < y + W * d ↔ a < d ∨ (a = d ∧ x < y) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;> omega

theorem iv_lex {p e s : Prop} [Decidable p] [Decidable e] [Decidable s] (h : ¬ (p ∧ e)) :
    (iv (p ∨ (e ∧ s)) : R) = iv p + iv e * iv s := by
  by_cases hp : p <;> by_cases he : e <;> by_cases hs : s <;> simp [iv, hp, he, hs] at h ⊢ <;> grind

theorem Segs.valFrom_init {β : Nat → R} {b : Nat → Bool} (bd n : Nat)
    (h : ∀ j, j < 2 * n → β j = bit (b j)) (m k : Nat) (e : k + m = n) :
    (Segs.init β bd n).valFrom k m = iv (numN b (2 * m) < bd % 4 ^ m) := by
  induction m generalizing k with
  | zero => rw [iv_neg (by simp [Nat.mod_one])]; rfl
  | succ m ih =>
    show (Segs.init β bd n).lt k + (Segs.init β bd n).eq k * _ = _
    rw [ih (k + 1) (by omega)]
    simp only [Segs.init, show n - 1 - k = m by omega]
    rw [digitFn_bits _ (h _ (by omega)) (h _ (by omega)),
      digitFn_bits _ (h _ (by omega)) (h _ (by omega)), numN_digit, Nat.mod_pow_succ,
      show bd / 4 ^ m % 4 = bdDigit bd m from rfl]
    have hx : numN b (2 * m) < 4 ^ m := by
      have := numN_lt b (2 * m); rwa [Nat.pow_mul] at this
    have hy : bd % 4 ^ m < 4 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hd : bdDigit bd m < 4 := Nat.mod_lt _ (by decide)
    rw [iv_congr (lex_lt hx hy (digit_lt b m) hd), iv_lex (by omega)]

def less (junk : Nat → R) (β : Nat → R) (bd n t : Nat) : R := ((Segs.init β bd n).steps junk t).lt 0

theorem Segs.val_one (s : Segs R) (h : s.n = 1) : s.val = s.lt 0 := by
  unfold Segs.val; rw [h]; simp only [Segs.valFrom]; grind

theorem less_mod (junk : Nat → R) {β : Nat → R} {b : Nat → Bool} (bd n t : Nat)
    (h : ∀ j, j < 2 * n → β j = bit (b j)) (h0 : 1 ≤ n) (ht : n ≤ 2 ^ t) :
    less junk β bd n t = iv (numN b (2 * n) < bd % 4 ^ n) := by
  unfold less
  rw [← Segs.val_one _ (by rw [Segs.steps_n]; exact segCount_one n t h0 ht), Segs.val_steps]
  exact Segs.valFrom_init bd n h n 0 (by omega)

theorem less_correct (junk : Nat → R) {β : Nat → R} {b : Nat → Bool} (bd n t : Nat)
    (h : ∀ j, j < 2 * n → β j = bit (b j)) (h0 : 1 ≤ n) (ht : n ≤ 2 ^ t) (hb : bd < 4 ^ n) :
    less junk β bd n t = iv (numN b (2 * n) < bd) := by
  rw [less_mod junk bd n t h h0 ht, Nat.mod_eq_of_lt hb]

theorem less44 (junk : Nat → R) {β : Nat → R} {b : Nat → Bool} (bd : Nat)
    (h : ∀ j, j < 44 → β j = bit (b j)) (hb : bd < 2 ^ 44) :
    less junk β bd 22 5 = iv (numN b 44 < bd) :=
  less_correct junk bd 22 5 h (by decide) (by decide) hb

theorem less46 (junk : Nat → R) {β : Nat → R} {b : Nat → Bool} (bd : Nat)
    (h : ∀ j, j < 46 → β j = bit (b j)) (hb : bd < 2 ^ 46) :
    less junk β bd 23 5 = iv (numN b 46 < bd) :=
  less_correct junk bd 23 5 h (by decide) (by decide) hb

end ring

end Sig.Circ
