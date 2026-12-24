import Model.Sign.Sample
namespace E2E.PF
open Lean.Grind Sig Sig.NP
attribute [local irreducible] sumTo

def fS (c : NP Int) : Int := sum127 (c * c.conj) (c * c.conj)
def fD (m : Int) (c : NP Int) : Int :=
  sumTo 127 fun j => (c.f ((j + 1 : Nat) + m) + c.f (m - (j + 1 : Nat))) * (c.f ((j + 1 : Nat) + m) + c.f (m - (j + 1 : Nat)))
def eps (b : Bool) : Int := if b then -1 else 1
def term (b : Bool) (m : Int) : NP Int := C (eps b) * mono m

def posLoop : List Nat → Nat → (Nat → Nat) → (Nat → Nat) × Nat
  | [], i, q => (q, i)
  | j :: rest, i, q =>
    if 256 ≤ i then (q, i)
    else if i < j then posLoop rest i q
    else posLoop rest (i + 1) fun t => if t = i - 207 then j else if q t = j then i else q t

structure PosInv (sign : Nat → Bool) (c : Nat → Int) (q : Nat → Nat) (i : Nat) : Prop where
  lo : 207 ≤ i
  hi : i ≤ 256
  lt : ∀ t, t < i - 207 → q t < i
  val : ∀ k, c k = sumTo (i - 207) fun t => if q t = k then eps (sign t) else 0

theorem PosInv.step {sign : Nat → Bool} {c : Nat → Int} {q : Nat → Nat} {i j : Nat} (h : PosInv sign c q i) (hi : i < 256)
    (hj : j ≤ i) : PosInv sign (sibStep c i j (sign (i + 49 - 256)))
      (fun t => if t = i - 207 then j else if q t = j then i else q t) (i + 1) where
  lo := by have := h.lo; omega
  hi := by omega
  lt t ht := by
    have := h.lo
    show (if t = i - 207 then j else if q t = j then i else q t) < _
    split
    · omega
    · have := h.lt t (by omega); split <;> omega
  val k := by
    have lo := h.lo
    rw [show i + 1 - 207 = (i - 207) + 1 by omega, sumTo_succ, show i + 49 - 256 = i - 207 by omega]
    simp only [if_true]
    unfold sibStep
    by_cases h1 : k = j
    · subst h1
      rw [if_pos rfl, if_pos rfl, sumTo_eq_zero fun t ht => by
        have := h.lt t ht
        rw [if_neg (show ¬ t = i - 207 by omega)]
        exact if_neg (by split <;> omega)]
      unfold eps; omega
    · rw [if_neg h1, if_neg (fun e : j = k => h1 e.symm), Int.add_zero]
      by_cases h2 : k = i
      · rw [if_pos h2, h.val j]
        refine sumTo_congr fun t ht => ?_
        have := h.lt t ht
        rw [if_neg (show ¬ t = i - 207 by omega)]
        by_cases h3 : q t = j
        · rw [if_pos h3, if_pos h3, if_pos h2.symm]
        · rw [if_neg h3, if_neg h3, if_neg (by omega)]
      · rw [if_neg h2, h.val k]
        refine sumTo_congr fun t ht => ?_
        rw [if_neg (show ¬ t = i - 207 by omega)]
        by_cases h3 : q t = j
        · rw [if_pos h3, if_neg (by omega), if_neg (by omega)]
        · rw [if_neg h3]

end E2E.PF
