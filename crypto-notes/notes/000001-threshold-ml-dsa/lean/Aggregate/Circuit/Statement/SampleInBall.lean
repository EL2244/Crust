import Aggregate.Circuit.Statement.Constants
/-! # SampleInBall over a finite byte stream

This module defines FIPS 204 Algorithm 29 (SampleInBall), run on a finite list of bytes. The verification predicate of section 4 of specs/moraine-two-layer.md
bounds how many bytes of this stream SampleInBall may read. -/

open Finset

namespace Aggregate.Circuit.Ball

/-- The Hamming weight of `c`: the number of indices `k` at which coefficient `c k` is nonzero. -/
def weight (c : Fin 256 → ℤ) : ℕ := #{k | c k ≠ 0}

/-- The challenge set B_w of FIPS 204, section 7.3. It holds the polynomials of 256 coefficients that each lie in {-1, 0,
1} and of which exactly `w` are nonzero. -/
def ball (w : ℕ) : Finset (Fin 256 → ℤ) :=
  {c ∈ Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ) | weight c = w}

theorem mem_ball {w : ℕ} {c : Fin 256 → ℤ} :
    c ∈ ball w ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ weight c = w := by
  simp [ball, Fintype.mem_piFinset]

end Aggregate.Circuit.Ball

open Finset

namespace Aggregate.Circuit.Ball

attribute [local irreducible] ball
set_option linter.constructorNameAsVariable false

/-- A byte, as an element of `Fin 256`. -/
abbrev Octet := Fin 256

/-- FIPS 204 Algorithm 13, BytesToBits: bit `k` of the string `s` is bit k mod 8 of byte k / 8 (rounded down), low bit
first. A byte past the end of `s` reads as zero. -/
def bytesToBits (s : List Octet) (k : ℕ) : Bool := (s.getD (k / 8) 0).val.testBit (k % 8)

/-- Lines 7 to 10 of Algorithm 29: read bytes from the stream and skip each one that is greater than `i`. It returns the
first byte `j` with `j` at most `i`, together with the unread rest of the stream. It returns `none` if the stream ends
first. -/
def squeezeLE (i : Fin 256) : List Octet → Option (Octet × List Octet)
  | [] => none
  | j :: r => if j > i then squeezeLE i r else some (j, r)

/-- The sign (-1)^h of a bit `h`: -1 if `h` is set and 1 otherwise. -/
def sgn (h : Bool) : ℤ := if h then -1 else 1

/-- Lines 11 and 12 of Algorithm 29: set coefficient `i` of `c` to the old coefficient `j`, then set coefficient `j` to
`sgn h`. When `i` equals `j`, the second write wins. -/
def swapIn (i j : Fin 256) (h : Bool) (c : Fin 256 → ℤ) : Fin 256 → ℤ :=
  Function.update (Function.update c i (c j)) j (sgn h)

/-- Lines 6 to 13 of Algorithm 29, for the given list of values of `i`. For each `i` it reads a byte `j` by `squeezeLE`
and applies `swapIn`, with the sign bit at position i + τ - 256 of `h`. It returns the final polynomial, or `none` if
the stream runs out. -/
def sibLoop (h : ℕ → Bool) : List (Fin 256) → (Fin 256 → ℤ) → List Octet → Option (Fin 256 → ℤ)
  | [], c, _ => some c
  | i :: is, c, s =>
    match squeezeLE i s with
    | none => none
    | some (j, r) => sibLoop h is (swapIn i j (h (i + τ - 256)) c) r

/-- This is the natural number `a` reduced mod 256, as an element of `Fin 256`. The indices that `sampleInBall` runs
through are all below 256, so the reduction does nothing there. -/
def idx (a : ℕ) : Fin 256 := ⟨a % 256, Nat.mod_lt _ (by norm_num)⟩

/-- The list of indices `a`, a + 1, up to a + n - 1, each taken as an element of `Fin 256` by `idx`. -/
def steps (a n : ℕ) : List (Fin 256) := (List.range' a n).map idx

/-- FIPS 204 Algorithm 29, SampleInBall, run on the stream `s`: the first 8 bytes give the sign bits, and `i` runs from
256 - τ to 255 over the remaining bytes, starting from the zero polynomial. It returns `none` if `s` has fewer than 8
bytes or runs out before the loop ends. -/
def sampleInBall (s : List Octet) : Option (Fin 256 → ℤ) :=
  if 8 ≤ s.length then sibLoop (bytesToBits (s.take 8)) (steps (256 - τ) τ) 0 (s.drop 8) else none

theorem steps_succ (a n : ℕ) : steps a (n + 1) = idx a :: steps (a + 1) n := by
  simp [steps, List.range'_succ]

theorem idx_val {a : ℕ} (ha : a < 256) : (idx a).val = a := Nat.mod_eq_of_lt ha

theorem sibLoop_nil_stream (h : ℕ → Bool) (i : Fin 256) (is : List (Fin 256)) (c : Fin 256 → ℤ) :
    sibLoop h (i :: is) c [] = none := by
  simp [sibLoop, squeezeLE]

theorem sibLoop_cons_stream (h : ℕ → Bool) (i : Fin 256) (is : List (Fin 256)) (c : Fin 256 → ℤ)
    (j : Octet) (r : List Octet) :
    sibLoop h (i :: is) c (j :: r) =
      if j ≤ i then sibLoop h is (swapIn i j (h (i + τ - 256)) c) r else sibLoop h (i :: is) c r := by
  by_cases hj : j ≤ i
  · have : ¬ j > i := not_lt.mpr hj
    simp [sibLoop, squeezeLE, this, hj]
  · have : j > i := not_le.mp hj
    simp [sibLoop, squeezeLE, this, hj]

/-- The ternary vectors of weight `m` whose coefficients vanish at every index at or above `a`. It states the loop
invariant of SampleInBall: before the step at index `a`, the state lies in this set with `m` the number of steps done. -/
def part (m a : ℕ) : Finset (Fin 256 → ℤ) := {c ∈ ball m | ∀ k : Fin 256, a ≤ k.val → c k = 0}

theorem mem_part {m a : ℕ} {c : Fin 256 → ℤ} :
    c ∈ part m a ↔ (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧ weight c = m ∧
      ∀ k : Fin 256, a ≤ k.val → c k = 0 := by
  simp [part, mem_ball, and_assoc]

attribute [local irreducible] part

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

theorem sibLoop_mem_part (h : ℕ → Bool) (s : List Octet) :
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

theorem state_before_step (h : ℕ → Bool) (s : List Octet) (n : ℕ) (hn : n ≤ 49) (c : Fin 256 → ℤ)
    (e : sibLoop h (steps 207 n) 0 s = some c) :
    c ∈ ball n ∧ ∀ k : Fin 256, 207 + n ≤ k.val → c k = 0 := by
  have := sibLoop_mem_part h s n 207 0 0 c (by omega) (by rw [part_zero]; simp) e
  rw [mem_part] at this
  rw [mem_ball]
  exact ⟨⟨this.1, by simpa using this.2.1⟩, this.2.2⟩

theorem sampleInBall_mem {s : List Octet} {c : Fin 256 → ℤ} (e : sampleInBall s = some c) :
    c ∈ ball 49 := by
  unfold sampleInBall at e
  split_ifs at e
  exact (state_before_step _ _ 49 le_rfl c e).1

theorem sibLoop_append (h : ℕ → Bool) (t : List Octet) (s : List Octet) :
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

theorem sampleInBall_append {s : List Octet} {c : Fin 256 → ℤ} (t : List Octet)
    (e : sampleInBall s = some c) : sampleInBall (s ++ t) = some c := by
  unfold sampleInBall at e ⊢
  split_ifs at e with hs
  rw [if_pos (by simp; omega), List.take_append_of_le_length hs, List.drop_append_of_le_length hs]
  exact sibLoop_append _ _ _ _ _ _ e

end Aggregate.Circuit.Ball
