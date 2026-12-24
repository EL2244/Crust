import Ml87.Glaze.Common.Tools.ChallengeStream
-- A copy of `Common.Tools.ChallengeCount` at the constants of ML-DSA-87.
/-! # Counts of streams for SampleInBall

Exact counts over all streams of a given length: every element of `B_60` comes equally often, and a recursion gives the
number of streams that run out. -/

open Finset

namespace Common.Challenge

attribute [local irreducible] ball part
set_option linter.constructorNameAsVariable false

theorem sum_ofFn_succ {α : Type*} [Fintype α] (L : ℕ) (G : List α → ℕ) :
    ∑ f : Fin (L + 1) → α, G (List.ofFn f) = ∑ b : α, ∑ g : Fin L → α, G (b :: List.ofFn g) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

theorem sum_ofFn_add {α : Type*} [Fintype α] (m n : ℕ) (G : List α → ℕ) :
    ∑ f : Fin (m + n) → α, G (List.ofFn f) =
      ∑ a : Fin m → α, ∑ g : Fin n → α, G (List.ofFn a ++ List.ofFn g) := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp [Fin.appendEquiv, List.ofFn_fin_append]

/-- The number of streams of L bytes that run out before the steps `is` are done. A step i rejects 255 - i bytes
and accepts i + 1. -/
def failCount : ℕ → List ℕ → ℕ
  | _, [] => 0
  | 0, _ :: _ => 1
  | L + 1, i :: is => (255 - i) * failCount L (i :: is) + (i + 1) * failCount L is

/-- The number of streams of L bytes whose accepted bytes are one given admissible sequence. -/
def okCount : ℕ → List ℕ → ℕ
  | L, [] => 256 ^ L
  | 0, _ :: _ => 0
  | L + 1, i :: is => (255 - i) * okCount L (i :: is) + okCount L is

/-- Sum of G over all admissible sequences of accepted bytes. -/
def sumPos (h : ℕ → Bool) (G : (Fin 256 → ℤ) → ℕ) : List (Fin 256) → (Fin 256 → ℤ) → ℕ
  | [], c => G c
  | i :: is, c => ∑ j ∈ Iic i, sumPos h G is (swapIn i j (h (i.val + 60 - 256)) c)

theorem sum_sibLoop (h : ℕ → Bool) (G : Option (Fin 256 → ℤ) → ℕ) (L : ℕ) :
    ∀ (is : List (Fin 256)) (c : Fin 256 → ℤ),
      ∑ f : Fin L → Byte, G (sibLoop h is c (List.ofFn f)) =
        okCount L (is.map Fin.val) * sumPos h (fun c => G (some c)) is c +
          failCount L (is.map Fin.val) * G none := by
  induction L with
  | zero =>
    intro is c
    cases is with
    | nil => simp [sibLoop, okCount, failCount, sumPos]
    | cons i is => simp [sibLoop_nil_stream, okCount, failCount]
  | succ L ih =>
    intro is c
    cases is with
    | nil => simp [sibLoop, okCount, failCount, sumPos]
    | cons i is =>
      rw [sum_ofFn_succ L fun s => G (sibLoop h (i :: is) c s)]
      have hsplit : ∀ b : Byte, ∑ g : Fin L → Byte, G (sibLoop h (i :: is) c (b :: List.ofFn g)) =
          if b ≤ i then
            okCount L (is.map Fin.val) * sumPos h (fun c => G (some c)) is (swapIn i b (h (i.val + 60 - 256)) c) +
              failCount L (is.map Fin.val) * G none
          else
            okCount L ((i :: is).map Fin.val) * sumPos h (fun c => G (some c)) (i :: is) c +
              failCount L ((i :: is).map Fin.val) * G none := by
        intro b
        simp only [sibLoop_cons_stream]
        split_ifs
        · exact ih _ _
        · exact ih _ _
      rw [sum_congr rfl fun b _ => hsplit b, sum_ite]
      have e1 : univ.filter (fun b : Byte => b ≤ i) = Iic i := by ext b; simp
      have e2 : univ.filter (fun b : Byte => ¬ b ≤ i) = Ioi i := by ext b; simp
      rw [e1, e2, sum_add_distrib, ← mul_sum, sum_const, sum_const, Fin.card_Iic, Fin.card_Ioi]
      simp only [List.map_cons, okCount, failCount, smul_eq_mul]
      have e3 : ∑ j ∈ Iic i, sumPos h (fun c => G (some c)) is (swapIn i j (h (i.val + 60 - 256)) c) =
          sumPos h (fun c => G (some c)) (i :: is) c := rfl
      rw [e3]
      have e4 : 256 - 1 - i.val = 255 - i.val := rfl
      rw [e4]
      ring

/-! ## Averaging the signs -/

/-- `sumPos` with the signs given as a list, one for each step. -/
def sumPos' (G : (Fin 256 → ℤ) → ℕ) : List (Fin 256) → List Bool → (Fin 256 → ℤ) → ℕ
  | [], _, c => G c
  | i :: is, bs, c => ∑ j ∈ Iic i, sumPos' G is bs.tail (swapIn i j (bs.headD false) c)

/-- Sum of G over all admissible accepted bytes and all signs. -/
def sumAll (G : (Fin 256 → ℤ) → ℕ) : List (Fin 256) → (Fin 256 → ℤ) → ℕ
  | [], c => G c
  | i :: is, c => ∑ j ∈ Iic i, ∑ b : Bool, sumAll G is (swapIn i j b c)

theorem sumPos_eq (h : ℕ → Bool) (G : (Fin 256 → ℤ) → ℕ) (n : ℕ) :
    ∀ (a : ℕ) (c : Fin 256 → ℤ), a + n ≤ 256 →
      sumPos h G (steps a n) c =
        sumPos' G (steps a n) (List.ofFn fun k : Fin n => h (a + k.val + 60 - 256)) c := by
  induction n with
  | zero => intro a c _; simp [steps, sumPos, sumPos']
  | succ n ih =>
    intro a c han
    have ha : (idx a).val = a := idx_val (by omega)
    rw [steps_succ, List.ofFn_succ]
    simp only [sumPos, sumPos', List.tail_cons, List.headD_cons, ha]
    refine sum_congr rfl fun j _ => ?_
    rw [ih (a + 1) _ (by omega)]
    have e : (fun k : Fin n => h (a + 1 + k.val + 60 - 256)) = fun k : Fin n => h (a + k.succ.val + 60 - 256) := by
      funext k
      rw [Fin.val_succ]
      congr 2
      omega
    rw [e]
    simp

theorem sum_sumPos' (G : (Fin 256 → ℤ) → ℕ) (n : ℕ) :
    ∀ (a : ℕ) (c : Fin 256 → ℤ),
      ∑ y : Fin n → Bool, sumPos' G (steps a n) (List.ofFn y) c = sumAll G (steps a n) c := by
  induction n with
  | zero => intro a c; simp [steps, sumPos', sumAll]
  | succ n ih =>
    intro a c
    rw [sum_ofFn_succ n fun bs => sumPos' G (steps a (n + 1)) bs c, steps_succ]
    simp only [sumPos', sumAll, List.tail_cons, List.headD_cons]
    rw [sum_comm (s := Iic (idx a))]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => ih _ _

/-- The 64 bits of 8 bytes. -/
def bits64 (z : Fin 8 → Byte) (k : Fin (60 + 4)) : Bool := bytesToBits (List.ofFn z) k

theorem bits64_bijective : Function.Bijective bits64 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z z' e => ?_, by simp⟩
  funext i
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 8
  · have hi := i.isLt
    have := congrFun e ⟨8 * i.val + t, by omega⟩
    have h1 : (8 * i.val + t) / 8 = i.val := by omega
    have h2 : (8 * i.val + t) % 8 = t := by omega
    simp only [bits64, bytesToBits, h1, h2] at this
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
      List.getElem_ofFn] at this
    exact this
  · have hp : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (z i).isLt hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (z' i).isLt hp)]

/-- The first 60 bits of 8 uniform bytes are 60 independent uniform bits. -/
theorem sum_signs (Φ : (Fin 60 → Bool) → ℕ) :
    ∑ z : Fin 8 → Byte, Φ (fun k => bytesToBits (List.ofFn z) k) = 2 ^ 4 * ∑ y, Φ y := by
  have h1 : ∑ z : Fin 8 → Byte, Φ (fun k => bytesToBits (List.ofFn z) k) =
      ∑ z : Fin 8 → Byte, (fun y : Fin (60 + 4) → Bool => Φ fun k => y (Fin.castAdd 4 k)) (bits64 z) := rfl
  rw [h1, bits64_bijective.sum_comp fun y => Φ fun k => y (Fin.castAdd 4 k),
    ← (Fin.appendEquiv 60 4).sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp [Fin.appendEquiv]

/-! ## One step of the shuffle is (m+1)-to-one onto the next set -/

/-- Undo a step: recover the earlier state and the sign. -/
def swapOut (i j : Fin 256) (c' : Fin 256 → ℤ) : Fin 256 → ℤ :=
  Function.update (Function.update c' j (c' i)) i 0

theorem swapOut_apply (i j : Fin 256) (c' : Fin 256 → ℤ) (k : Fin 256) :
    swapOut i j c' k = if k = i then 0 else if k = j then c' i else c' k := by
  simp [swapOut, Function.update_apply]

theorem swapIn_swapOut (i j : Fin 256) (c' : Fin 256 → ℤ) (h1 : c' j = -1 ∨ c' j = 0 ∨ c' j = 1)
    (h0 : c' j ≠ 0) : swapIn i j (decide (c' j = -1)) (swapOut i j c') = c' := by
  funext k
  simp only [swapIn_apply, swapOut_apply]
  by_cases hkj : k = j
  · subst hkj
    rcases h1 with h | h | h
    · simp [h, sgn]
    · exact absurd h h0
    · simp [h, sgn]
  · by_cases hki : k = i
    · subst hki
      have : ¬ j = k := fun e => hkj e.symm
      simp [hkj, this]
    · simp [hkj, hki]

theorem swapOut_swapIn (i j : Fin 256) (b : Bool) (c : Fin 256 → ℤ) (hi : c i = 0) :
    swapOut i j (swapIn i j b c) = c := by
  funext k
  simp only [swapIn_apply, swapOut_apply]
  by_cases hki : k = i
  · simp [hki, hi]
  · by_cases hkj : k = j
    · subst hkj
      have : ¬ i = k := fun e => hki e.symm
      simp [hki, this]
    · simp [hkj, hki]

end Common.Challenge
