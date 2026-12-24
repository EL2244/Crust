import Common.Tools.ChallengeSet
/-! # SampleInBall over a stream of bytes

The output of the hash is a finite list of bytes, and the algorithm returns `none` when it would read past the end. -/

open Finset

namespace Common.Challenge

attribute [local irreducible] ball
set_option linter.constructorNameAsVariable false

/-- A byte. -/
abbrev Byte := Fin 256

/-- Algorithm 13, BytesToBits: bit k of the string is bit (k mod 8) of byte ⌊k/8⌋, little-endian. -/
def bytesToBits (s : List Byte) (k : ℕ) : Bool := (s.getD (k / 8) 0).val.testBit (k % 8)

/-- Lines 7 to 10: squeeze one byte j, and squeeze again while j > i. Returns j and the unread stream. -/
def squeezeLE (i : Fin 256) : List Byte → Option (Byte × List Byte)
  | [] => none
  | j :: r => if j > i then squeezeLE i r else some (j, r)

/-- (-1)^h for a bit h. -/
def sgn (h : Bool) : ℤ := if h then -1 else 1

/-- Lines 11 and 12: c_i ← c_j, then c_j ← (-1)^h. -/
def swapIn (i j : Fin 256) (h : Bool) (c : Fin 256 → ℤ) : Fin 256 → ℤ :=
  Function.update (Function.update c i (c j)) j (sgn h)

/-- Lines 6 to 13, for the list of values that i takes. -/
def sibLoop (h : ℕ → Bool) : List (Fin 256) → (Fin 256 → ℤ) → List Byte → Option (Fin 256 → ℤ)
  | [], c, _ => some c
  | i :: is, c, s =>
    match squeezeLE i s with
    | none => none
    | some (j, r) => sibLoop h is (swapIn i j (h (i + τ - 256)) c) r

/-- The index a as an element of Fin 256 (a is below 256 wherever it is used). -/
def idx (a : ℕ) : Fin 256 := ⟨a % 256, Nat.mod_lt _ (by norm_num)⟩

/-- i from a to a + n - 1. -/
def steps (a n : ℕ) : List (Fin 256) := (List.range' a n).map idx

/-- Algorithm 29, SampleInBall, reading the XOF output `s`: the first 8 bytes give the signs, and i runs from
256 - τ to 255. -/
def sampleInBall (s : List Byte) : Option (Fin 256 → ℤ) :=
  if 8 ≤ s.length then sibLoop (bytesToBits (s.take 8)) (steps (256 - τ) τ) 0 (s.drop 8) else none

theorem steps_succ (a n : ℕ) : steps a (n + 1) = idx a :: steps (a + 1) n := by
  simp [steps, List.range'_succ]

theorem idx_val {a : ℕ} (ha : a < 256) : (idx a).val = a := Nat.mod_eq_of_lt ha

/-! ## The loop read one byte at a time -/

theorem sibLoop_nil_stream (h : ℕ → Bool) (i : Fin 256) (is : List (Fin 256)) (c : Fin 256 → ℤ) :
    sibLoop h (i :: is) c [] = none := by
  simp [sibLoop, squeezeLE]

/-- A byte `j ≤ i` ends step `i`, and a larger byte is skipped. -/
theorem sibLoop_cons_stream (h : ℕ → Bool) (i : Fin 256) (is : List (Fin 256)) (c : Fin 256 → ℤ)
    (j : Byte) (r : List Byte) :
    sibLoop h (i :: is) c (j :: r) =
      if j ≤ i then sibLoop h is (swapIn i j (h (i + τ - 256)) c) r else sibLoop h (i :: is) c r := by
  by_cases hj : j ≤ i
  · have : ¬ j > i := not_lt.mpr hj
    simp [sibLoop, squeezeLE, this, hj]
  · have : j > i := not_le.mp hj
    simp [sibLoop, squeezeLE, this, hj]

/-! ## The invariant -/

/-- Ternary vectors of weight m that vanish at every position ≥ a. -/
def part (m a : ℕ) : Finset (Fin 256 → ℤ) := {c ∈ ball m | ∀ k : Fin 256, a ≤ k.val → c k = 0}

theorem mem_part {m a : ℕ} {c : Fin 256 → ℤ} :
    c ∈ part m a ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ weight c = m ∧
      ∀ k : Fin 256, a ≤ k.val → c k = 0 := by
  simp [part, mem_ball, and_assoc]

attribute [local irreducible] part

theorem part_full (m : ℕ) : part m 256 = ball m := by
  ext c
  rw [mem_part, mem_ball]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun k hk => absurd k.isLt (by omega)⟩

theorem part_zero (a : ℕ) : part 0 a = {0} := by
  ext c
  rw [mem_part, mem_singleton]
  constructor
  · rintro ⟨_, h2, _⟩
    funext k
    by_contra hk
    have : k ∈ ({k | c k ≠ 0} : Finset (Fin 256)) := by simpa using hk
    rw [weight, card_eq_zero] at h2
    rw [h2] at this
    simp at this
  · rintro rfl
    simp [weight]

theorem sgn_ne_zero (h : Bool) : sgn h ≠ 0 := by cases h <;> simp [sgn]

theorem sgn_cases (h : Bool) : sgn h = -1 ∨ sgn h = 0 ∨ sgn h = 1 := by cases h <;> simp [sgn]

theorem swapIn_apply (i j : Fin 256) (h : Bool) (c : Fin 256 → ℤ) (k : Fin 256) :
    swapIn i j h c k = if k = j then sgn h else if k = i then c j else c k := by
  simp [swapIn, Function.update_apply]

/-- One step adds exactly one nonzero entry when c_i = 0. -/
theorem weight_swapIn {i j : Fin 256} {c : Fin 256 → ℤ} (h : Bool) (hi : c i = 0) :
    weight (swapIn i j h c) = weight c + 1 := by
  unfold weight
  by_cases hj : c j = 0
  · have : univ.filter (fun k => swapIn i j h c k ≠ 0) = insert j (univ.filter fun k => c k ≠ 0) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, swapIn_apply]
      by_cases hkj : k = j
      · simp [hkj, sgn_ne_zero]
      · by_cases hki : k = i
        · subst hki; simp [hkj, hj, hi]
        · simp [hkj, hki]
    rw [this, card_insert_of_notMem (by simp [hj])]
  · have : univ.filter (fun k => swapIn i j h c k ≠ 0) = insert i (univ.filter fun k => c k ≠ 0) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, swapIn_apply]
      by_cases hkj : k = j
      · simp [hkj, sgn_ne_zero, hj]
      · by_cases hki : k = i
        · subst hki; simp [hkj, hj]
        · simp [hkj, hki]
    rw [this, card_insert_of_notMem (by simp [hi])]

theorem swapIn_mem_part {m : ℕ} {i j : Fin 256} {c : Fin 256 → ℤ} (h : Bool) (hc : c ∈ part m i.val)
    (hj : j ≤ i) : swapIn i j h c ∈ part (m + 1) (i.val + 1) := by
  rw [mem_part] at hc ⊢
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
  · rw [swapIn_apply]
    split_ifs
    · exact sgn_cases h
    · exact h1 j
    · exact h1 k
  · rw [weight_swapIn h (h3 i le_rfl), h2]
  · have hkj : k ≠ j := by
      intro e; have := Fin.le_def.mp hj; omega
    have hki : k ≠ i := by
      intro e; omega
    rw [swapIn_apply, if_neg hkj, if_neg hki]
    exact h3 k (by omega)

theorem sibLoop_mem_part (h : ℕ → Bool) (s : List Byte) :
    ∀ (n a m : ℕ) (c c' : Fin 256 → ℤ), a + n ≤ 256 → c ∈ part m a →
      sibLoop h (steps a n) c s = some c' → c' ∈ part (m + n) (a + n) := by
  induction s with
  | nil =>
    intro n a m c c' _ hc e
    cases n with
    | zero => simp [steps, sibLoop] at e; subst e; simpa using hc
    | succ n => rw [steps_succ, sibLoop_nil_stream] at e; cases e
  | cons j r ih =>
    intro n a m c c' han hc e
    cases n with
    | zero => simp [steps, sibLoop] at e; subst e; simpa using hc
    | succ n =>
      have ha : (idx a).val = a := idx_val (by omega)
      rw [steps_succ, sibLoop_cons_stream] at e
      split_ifs at e with hj
      · have hc' : c ∈ part m (idx a).val := by rw [ha]; exact hc
        have h2 := swapIn_mem_part (h ((idx a).val + τ - 256)) hc' hj
        rw [ha] at h2 e
        have := ih n (a + 1) (m + 1) _ c' (by omega) h2 e
        have e1 : m + 1 + n = m + (n + 1) := by omega
        have e2 : a + 1 + n = a + (n + 1) := by omega
        rwa [e1, e2] at this
      · rw [← steps_succ] at e
        exact ih (n + 1) a m c c' han hc e

/-- After the steps
207, ..., 207 + n - 1 the state is ternary, has weight n, and vanishes at every position ≥ 207 + n. -/
theorem state_before_step (h : ℕ → Bool) (s : List Byte) (n : ℕ) (hn : n ≤ 49) (c : Fin 256 → ℤ)
    (e : sibLoop h (steps 207 n) 0 s = some c) :
    c ∈ ball n ∧ ∀ k : Fin 256, 207 + n ≤ k.val → c k = 0 := by
  have := sibLoop_mem_part h s n 207 0 0 c (by omega) (by rw [part_zero]; simp) e
  rw [mem_part] at this
  rw [mem_ball]
  exact ⟨⟨this.1, by simpa using this.2.1⟩, this.2.2⟩

/-- The result has exactly 49 entries other than 0, each -1 or 1. -/
theorem sampleInBall_mem {s : List Byte} {c : Fin 256 → ℤ} (e : sampleInBall s = some c) :
    c ∈ ball 49 := by
  unfold sampleInBall at e
  split_ifs at e
  exact (state_before_step _ _ 49 le_rfl c e).1

theorem sibLoop_append (h : ℕ → Bool) (t : List Byte) (s : List Byte) :
    ∀ (is : List (Fin 256)) (c c' : Fin 256 → ℤ),
      sibLoop h is c s = some c' → sibLoop h is c (s ++ t) = some c' := by
  induction s with
  | nil =>
    intro is c c' e
    cases is with
    | nil => simpa [sibLoop] using e
    | cons i is => rw [sibLoop_nil_stream] at e; cases e
  | cons j r ih =>
    intro is c c' e
    cases is with
    | nil => simpa [sibLoop] using e
    | cons i is =>
      rw [List.cons_append, sibLoop_cons_stream]
      rw [sibLoop_cons_stream] at e
      split_ifs at e ⊢ <;> exact ih _ _ _ e

/-- Once a prefix of the stream suffices, later bytes do not matter. So "needs more than B bytes" is the event
that the algorithm returns `none` on the first B bytes. -/
theorem sampleInBall_append {s : List Byte} {c : Fin 256 → ℤ} (t : List Byte)
    (e : sampleInBall s = some c) : sampleInBall (s ++ t) = some c := by
  unfold sampleInBall at e ⊢
  split_ifs at e with hs
  rw [if_pos (by simp; omega), List.take_append_of_le_length hs, List.drop_append_of_le_length hs]
  exact sibLoop_append _ _ _ _ _ _ e

end Common.Challenge
