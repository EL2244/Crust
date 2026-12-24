import Model.Sign.Sample
namespace E2E.PF
open Lean.Grind Sig Sig.NP
attribute [local irreducible] sumTo

def fS (c : NP Int) : Int := sum127 (c * c.conj) (c * c.conj)
def fD (m : Int) (c : NP Int) : Int :=
  sumTo 127 fun j => (c.f ((j + 1 : Nat) + m) + c.f (m - (j + 1 : Nat))) * (c.f ((j + 1 : Nat) + m) + c.f (m - (j + 1 : Nat)))
def eps (b : Bool) : Int := if b then -1 else 1
def term (b : Bool) (m : Int) : NP Int := C (eps b) * mono m

theorem term_f (b : Bool) (m k : Int) : (term b m).f k = eps b * delta (k - m) := C_mul_f _ _ _

theorem mul_conj_add (c : NP Int) (b : Bool) (m : Int) (j : Nat) (hj : j < 127) :
    ((c + term b m) * (c + term b m).conj).coeff (j + 1)
      = (c * c.conj).coeff (j + 1) + eps b * (c.f ((j + 1 : Nat) + m) + c.f (m - (j + 1 : Nat))) := by
  have e : (c + term b m) * (c + term b m).conj = c * c.conj + (C (eps b) * (mono (-m) * c) + (C (eps b) * (mono m * c.conj) +
      C (eps b) * (C (eps b) * (mono m * mono (-m))))) := by
    rw [conj_add, term, conj_mul, conj_C, conj_mono]; grind
  rw [e, ← mono_add]
  unfold coeff
  rw [add_f, add_f, add_f, C_mul_f, C_mul_f, C_mul_f, C_mul_f, mono_mul_f, mono_mul_f, conj_f]
  have z : (mono (m + -m) : NP Int).f ((j + 1 : Nat) : Int) = 0 := by
    show delta _ = 0
    unfold delta; rw [if_neg (by omega), if_neg (by omega)]
  rw [z, show ((j + 1 : Nat) : Int) - -m = (j + 1 : Nat) + m by omega, show -(((j + 1 : Nat) : Int) - m) = m - (j + 1 : Nat) by omega]
  grind

theorem fS_both (c : NP Int) (m : Int) : fS (c + term true m) + fS (c + term false m) = 2 * fS c + 2 * fD m c := by
  unfold fS fD sum127
  rw [← sumTo_add, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  refine sumTo_congr fun j hj => ?_
  rw [mul_conj_add c true m j hj, mul_conj_add c false m j hj]
  simp only [eps]; grind

theorem fD_both (c : NP Int) (m r : Int) :
    fD m (c + term true r) + fD m (c + term false r) = 2 * fD m c + 2 * fD m (mono r) := by
  unfold fD
  rw [← sumTo_add, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  refine sumTo_congr fun j _ => ?_
  simp only [add_f, term, C_mul_f, eps]; grind

theorem fD_mono (m r : Int) : fD m (mono r) ≤ 1 := by
  let j0 : Nat := if (r - m) % 256 < 128 then ((r - m) % 256).toNat - 1 else ((m - r) % 256).toNat - 1
  have h : fD m (mono r) ≤ sumTo 127 fun j => if j = j0 then (1 : Int) else 0 := by
    refine sumTo_le fun j hj => ?_
    show (delta _ + delta _) * (delta _ + delta _) ≤ _
    unfold delta
    simp only [j0]
    repeat' split
    all_goals first | decide | omega
  by_cases hj : j0 < 127
  · rw [sumTo_single 127 j0 _ hj (fun k _ hk => if_neg hk), if_pos rfl] at h; exact h
  · rw [sumTo_eq_zero (fun k hk => if_neg (by omega))] at h; omega

theorem exists_signs (n : Nat) : ∀ (q : Nat → Int) (c : NP Int), ∃ s : Nat → Bool,
    2 * fS (c + sumTo n fun t => term (s t) (q t)) ≤ 2 * fS c + 2 * sumTo n (fun t => fD (q t) c) + n * (n - 1) := by
  induction n with
  | zero =>
    intro q c
    refine ⟨fun _ => false, ?_⟩
    rw [sumTo_zero, sumTo_zero, show c + 0 = c by grind]; omega
  | succ n ih =>
    intro q c
    have a := fS_both c (q 0)
    have b : sumTo n (fun t => fD (q (t + 1)) (c + term true (q 0))) + sumTo n (fun t => fD (q (t + 1)) (c + term false (q 0)))
        ≤ 2 * sumTo n (fun t => fD (q (t + 1)) c) + 2 * n := by
      rw [← sumTo_add, ← sumTo_mul_left]
      have e : (2 * n : Int) = sumTo n fun _ => (2 : Int) := by rw [sumTo_const]; exact Int.mul_comm _ _
      rw [e, ← sumTo_add]
      exact sumTo_le fun t _ => by have := fD_both c (q (t + 1)) (q 0); have := fD_mono (q (t + 1)) (q 0); omega
    have key : ∃ b0 : Bool, fS (c + term b0 (q 0)) + sumTo n (fun t => fD (q (t + 1)) (c + term b0 (q 0)))
        ≤ fS c + fD (q 0) c + sumTo n (fun t => fD (q (t + 1)) c) + n := by
      by_cases h : fS (c + term true (q 0)) + sumTo n (fun t => fD (q (t + 1)) (c + term true (q 0)))
          ≤ fS c + fD (q 0) c + sumTo n (fun t => fD (q (t + 1)) c) + n
      · exact ⟨true, h⟩
      · exact ⟨false, by omega⟩
    obtain ⟨b0, hb⟩ := key
    obtain ⟨s, hs⟩ := ih (fun t => q (t + 1)) (c + term b0 (q 0))
    refine ⟨fun t => match t with | 0 => b0 | t + 1 => s t, ?_⟩
    rw [sumTo_succ', sumTo_succ']
    have e : c + (term b0 (q 0) + sumTo n fun t => term (s t) (q (t + 1))) = c + term b0 (q 0) + sumTo n fun t => term (s t) (q (t + 1)) := by
      grind
    show 2 * fS (c + (term b0 (q 0) + sumTo n fun t => term (s t) (q (t + 1)))) ≤ _
    rw [e]
    have e2 : ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) - 1) = n * (n - 1) + 2 * n := by
      rw [Int.natCast_succ]; grind
    rw [e2]; omega

theorem fS_zero : fS 0 = 0 := by
  unfold fS sum127
  refine sumTo_eq_zero fun j _ => ?_
  rw [show (0 : NP Int) * conj 0 = 0 by grind]
  show (0 : NP Int).f _ * _ = 0
  rw [zero_f]; omega
theorem fD_zero (m : Int) : fD m 0 = 0 := sumTo_eq_zero fun j _ => by rw [zero_f, zero_f]; omega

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

theorem posLoop_inv (sign : Nat → Bool) (bytes : List Nat) {i : Nat} {c : Nat → Int} {q : Nat → Nat} (h : PosInv sign c q i) :
    PosInv sign (sibLoop sign bytes i c).1 (posLoop bytes i q).1 (posLoop bytes i q).2 := by
  induction bytes generalizing i c q with
  | nil => exact h
  | cons j rest ih =>
    unfold sibLoop posLoop
    split
    · exact h
    · split
      · exact ih h
      · exact ih (h.step (by omega) (by omega))

theorem exists_pass (bytes : List Nat) : ∃ s : Nat → Bool, ∀ sign : Nat → Bool, (∀ t, t < 49 → sign t = s t) →
    Filter (sampleInBall sign bytes) := by
  let r := posLoop bytes 207 fun _ => 0
  obtain ⟨s, hs⟩ := exists_signs (r.2 - 207) (fun t => (r.1 t : Int)) 0
  refine ⟨s, fun sign he => ?_⟩
  have h : PosInv sign (sibLoop sign bytes 207 fun _ => 0).1 r.1 r.2 :=
    posLoop_inv sign bytes ⟨by omega, by omega, fun t ht => by omega, fun k => by rw [Nat.sub_self, sumTo_zero]⟩
  have lo := h.lo
  have hi := h.hi
  have e : sampleInBall sign bytes = 0 + sumTo (r.2 - 207) fun t => term (s t) (r.1 t) := by
    refine ext_coeff fun k hk => ?_
    rw [sampleInBall, coeff_ofCoeffs _ hk, h.val k]
    unfold coeff
    rw [add_f, zero_f, Int.zero_add, sumTo_f]
    refine sumTo_congr fun t ht => ?_
    have := h.lt t ht
    rw [term_f, he t (by omega)]
    unfold delta
    by_cases h1 : r.1 t = k
    · rw [if_pos h1, if_pos (by omega), Int.mul_one]
    · rw [if_neg h1, if_neg (by omega), if_neg (by omega), Int.mul_zero]
  rw [fS_zero, sumTo_eq_zero fun t _ => fD_zero _] at hs
  show fS _ ≤ 1250
  rw [e]
  have b : ∀ n : Nat, n < 50 → (n : Int) * (n - 1) ≤ 2352 := by decide
  have := b (r.2 - 207) (by omega)
  omega

end E2E.PF
