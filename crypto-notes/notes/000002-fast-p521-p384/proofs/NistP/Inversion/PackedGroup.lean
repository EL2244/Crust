import NistP.Inversion.Matrix

/-!
# A group of steps on packed words, at the level of integers

A group of `N` steps is steered by the low `N` bits `f0, g0` of `f, g`.  Adding multiples of `2^N` to
`f0` and `g0` changes no decision, and the multiples are carried along linearly.  So the *same* division
steps, run on the two integers `f0` and `g0 + 2^a 2^N`, end in `f' + 2^a v` and `g' + 2^a r`: the low
results and the second column of the matrix share two machine words. (With both columns in the words, as
in Bernstein et al. (EUROCRYPT 2026) and s2n-bignum, this layout has room for 20 steps; with one column for 30,
for 31 with a negative mark (`PackedWide`), or for 27 in the steps that select by `bzhi`.)  The first column is recovered from `u f0 + v g0 = 2^N f'`
and `-1/f0` modulo a power of two, and the low bits of the next group from one number `γ` that is known
before the group ends.
-/
namespace NistP.Inversion

/-- After `i ≤ N` steps from `(f + a 2^N, g + b 2^N)` the pair is that of `(f, g)` plus
`2^(N-i)` times the matrix applied to `(a, b)`; counter and matrix are those of `(f, g)`. -/
theorem run_add_high (r : Rule) (s : State) (ho : s.f % 2 = 1) (i j : Nat) (a b : Int) :
    run r ⟨s.y, s.f + a * 2 ^ (i + j), s.g + b * 2 ^ (i + j)⟩ i =
      ⟨(run r s i).y, (run r s i).f + 2 ^ j * ((mat r s i).u * a + (mat r s i).v * b),
        (run r s i).g + 2 ^ j * ((mat r s i).q * a + (mat r s i).r * b)⟩ ∧
    mat r ⟨s.y, s.f + a * 2 ^ (i + j), s.g + b * 2 ^ (i + j)⟩ i = mat r s i := by
  set t : State := ⟨s.y, s.f + a * 2 ^ (i + j), s.g + b * 2 ^ (i + j)⟩ with ht
  have hc : State.Cong (i + j) s t := ⟨rfl, by simp [ht], by simp [ht]⟩
  obtain ⟨h1, h2⟩ := run_cong r i j hc ho
  have hto : t.f % 2 = 1 ∨ i = 0 := by
    rcases i with _ | i
    · exact .inr rfl
    · left; rw [← ho]; exact (State.Cong.parity (hc.mono (by omega : 0 + 1 ≤ _))).1.symm
  refine ⟨?_, h2.symm⟩
  rcases hto with hto | rfl
  swap
  · simp [ht, Mat.one, mul_comm]
  obtain ⟨a1, a2⟩ := mat_spec r s ho i
  obtain ⟨b1, b2⟩ := mat_spec r t hto i
  rw [← h2] at b1 b2
  have hp : (2 : Int) ^ i ≠ 0 := by positivity
  have e1 : (run r t i).f = (run r s i).f + 2 ^ j * ((mat r s i).u * a + (mat r s i).v * b) := by
    apply mul_left_cancel₀ hp; simp only [ht] at b1 ⊢; linear_combination b1 - a1
  have e2 : (run r t i).g = (run r s i).g + 2 ^ j * ((mat r s i).q * a + (mat r s i).r * b) := by
    apply mul_left_cancel₀ hp; simp only [ht] at b2 ⊢; linear_combination b2 - a2
  rw [← e1, ← e2, h1.1]

/-- STATUS: The long numbers after a group from the short ones: if `f0` is odd, `f = f0 + 2^N F` and
`g = g0 + 2^N G`, then `N` steps give `f' + u F + v G` and `g' + q F + r G`, where `f', g'` and the
matrix come from `N` steps on `(f0, g0)`. -/
theorem run_split (r : Rule) (s : State) (ho : s.f % 2 = 1) (N : Nat) (a b : Int) :
    run r ⟨s.y, s.f + a * 2 ^ N, s.g + b * 2 ^ N⟩ N =
      ⟨(run r s N).y, (run r s N).f + ((mat r s N).u * a + (mat r s N).v * b),
        (run r s N).g + ((mat r s N).q * a + (mat r s N).r * b)⟩ := by
  simpa using (run_add_high r s ho N 0 a b).1

/-- STATUS: Packed group: for odd `f0`, `N` steps on the integers `(f0, g0 + m 2^N)` end in
`(f' + m v, g' + m r)`, with the counter of the run on `(f0, g0)`. -/
theorem run_packed (r : Rule) (s : State) (ho : s.f % 2 = 1) (N : Nat) (m : Int) :
    run r ⟨s.y, s.f, s.g + m * 2 ^ N⟩ N =
      ⟨(run r s N).y, (run r s N).f + m * (mat r s N).v, (run r s N).g + m * (mat r s N).r⟩ := by
  simpa [mul_comm] using run_split r s ho N 0 m

/-- From `N`-bit numbers the results stay below `2^N` in size. -/
theorem run_low_abs_lt (r : Rule) (s : State) (ho : s.f % 2 = 1) {N : Nat} (hN : 0 < N) (i : Nat) :
    |(run r (s.low N) i).f| < 2 ^ N ∧ |(run r (s.low N) i).g| < 2 ^ N := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have ho' : (s.low N).f % 2 = 1 := by
    rw [← ho]; exact (State.Cong.parity ((s.cong_low N).mono (by omega : 0 + 1 ≤ _))).1.symm
  have := run_abs_le r (s.low N) ho' (B := 2 ^ N - 1)
    (by have := Int.emod_nonneg s.f hp.ne'; have := Int.emod_lt_of_pos s.f hp
        rw [abs_le]; simp only [State.low]; omega)
    (by have := Int.emod_nonneg s.g hp.ne'; have := Int.emod_lt_of_pos s.g hp
        rw [abs_le]; simp only [State.low]; omega) i
  omega

theorem State.low_odd (s : State) (ho : s.f % 2 = 1) {N : Nat} (hN : 0 < N) :
    (s.low N).f % 2 = 1 := by
  rw [← ho]; exact (State.Cong.parity ((s.cong_low N).mono (by omega : 0 + 1 ≤ _))).1.symm

/-- The upper field of a packed number: add half the field's unit and shift. -/
theorem field_high {x v P h : Int} (h1 : 0 ≤ x + h) (h2 : x + h < P) :
    (x + P * v + h) / P = v := by
  have hP : 0 < P := by omega
  rw [show x + P * v + h = (x + h) + P * v by ring, Int.add_mul_ediv_left _ _ hP.ne',
    Int.ediv_eq_zero_of_lt h1 h2, zero_add]

/-- The lower field of a packed number: sign extension of the low `k` bits. -/
theorem field_low {x v : Int} {k : Nat} (h1 : -2 ^ k ≤ 2 * x) (h2 : 2 * x < 2 ^ k) :
    Int.bmod (x + 2 ^ k * v) (2 ^ k) = x := by
  have : Int.bmod (x + 2 ^ k * v) (2 ^ k) = Int.bmod x (2 ^ k) := by
    have := Int.add_mul_bmod_self_left x (2 ^ k) v
    simpa using this
  rw [this]; apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

/-- A number is determined by its residue and its size. -/
theorem bmod_eq_of_dvd {x z : Int} {k : Nat} (h : (2 : Int) ^ k ∣ z - x) (h1 : -2 ^ k ≤ 2 * x)
    (h2 : 2 * x < 2 ^ k) : Int.bmod z (2 ^ k) = x := by
  obtain ⟨v, hv⟩ := h
  rw [show z = x + 2 ^ k * v by linear_combination hv]; exact field_low h1 h2

/-- The first column modulo `2^k` from the second column, the results and `w = -1/f` modulo `2^k`. -/
theorem first_column_dvd (r : Rule) (s : State) (ho : s.f % 2 = 1) (N k : Nat) {w : Int}
    (hw : (2 : Int) ^ k ∣ w * s.f + 1) :
    (2 : Int) ^ k ∣ w * ((mat r s N).v * s.g - 2 ^ N * (run r s N).f) - (mat r s N).u ∧
    (2 : Int) ^ k ∣ w * ((mat r s N).r * s.g - 2 ^ N * (run r s N).g) - (mat r s N).q := by
  obtain ⟨a1, a2⟩ := mat_spec r s ho N
  constructor
  · rw [show w * ((mat r s N).v * s.g - 2 ^ N * (run r s N).f) - (mat r s N).u =
      -(mat r s N).u * (w * s.f + 1) by linear_combination (-w) * a1]
    exact hw.mul_left _
  · rw [show w * ((mat r s N).r * s.g - 2 ^ N * (run r s N).g) - (mat r s N).q =
      -(mat r s N).q * (w * s.f + 1) by linear_combination (-w) * a2]
    exact hw.mul_left _

/-- STATUS: Recovery of the first column: for odd `f0`, with `w f0 = -1` modulo `2^k` and `k ≥ N + 2`, `u` is
the signed residue of `w (v g0 - 2^N f')` modulo `2^k`, and `q` that of `w (r g0 - 2^N g')`. -/
theorem first_column (r : Rule) (s : State) (ho : s.f % 2 = 1) {N k : Nat} (hk : N + 2 ≤ k)
    {w : Int} (hw : (2 : Int) ^ k ∣ w * s.f + 1) :
    Int.bmod (w * ((mat r s N).v * s.g - 2 ^ N * (run r s N).f)) (2 ^ k) = (mat r s N).u ∧
    Int.bmod (w * ((mat r s N).r * s.g - 2 ^ N * (run r s N).g)) (2 ^ k) = (mat r s N).q := by
  obtain ⟨d1, d2⟩ := first_column_dvd r s ho N k hw
  obtain ⟨n1, n2⟩ := mat_rowsLe r s N
  have hp : (2 : Int) ^ (N + 2) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hq : (0 : Int) < 2 ^ N := by positivity
  rw [pow_add] at hp
  have := abs_nonneg (mat r s N).v; have := abs_nonneg (mat r s N).r
  have := abs_le.1 (le_refl |(mat r s N).u|); have := abs_le.1 (le_refl |(mat r s N).q|)
  exact ⟨bmod_eq_of_dvd d1 (by omega) (by omega), bmod_eq_of_dvd d2 (by omega) (by omega)⟩

/-- STATUS: The hand-over of two inner batches: if `f0` is odd, `f = f0 + 2^N F`, `g = g0 + 2^N G`, `w f0 = -1` and
`γ = G + w g0 F` modulo `2^j` for some `j ≤ N`, then the long numbers after the inner batch are
`f' + v γ` and `g' + r γ` modulo `2^j`; the first column is not needed. -/
theorem joint (r : Rule) (s : State) (ho : s.f % 2 = 1) {N j : Nat} (hj : j ≤ N) (F G : Int)
    {w γ : Int} (hw : (2 : Int) ^ j ∣ w * s.f + 1) (hγ : (2 : Int) ^ j ∣ γ - (G + w * s.g * F)) :
    State.Cong j (run r ⟨s.y, s.f + F * 2 ^ N, s.g + G * 2 ^ N⟩ N)
      ⟨(run r s N).y, (run r s N).f + (mat r s N).v * γ, (run r s N).g + (mat r s N).r * γ⟩ := by
  rw [run_split r s ho]
  obtain ⟨d1, d2⟩ := first_column_dvd r s ho N j hw
  have hN : (2 : Int) ^ j ∣ 2 ^ N := pow_dvd_pow 2 hj
  refine ⟨rfl, ?_, ?_⟩
  · have := ((d1.mul_left (-F)).sub (hN.mul_left (w * F * (run r s N).f))).sub
      (hγ.mul_left (mat r s N).v)
    convert this using 1; ring
  · have := ((d2.mul_left (-F)).sub (hN.mul_left (w * F * (run r s N).g))).sub
      (hγ.mul_left (mat r s N).r)
    convert this using 1; ring

/-! ## `-1/f` modulo a power of two -/

/-- One Newton step `w ↦ w (f w + 2)` doubles the number of correct bits of `-1/f`. -/
theorem newton_neg_inv {f w : Int} {k : Nat} (h : (2 : Int) ^ k ∣ w * f + 1) :
    (2 : Int) ^ (2 * k) ∣ w * (f * w + 2) * f + 1 := by
  rw [show w * (f * w + 2) * f + 1 = (w * f + 1) * (w * f + 1) by ring, two_mul, pow_add]
  exact mul_dvd_mul h h

/-- The form with two independent multiplications a round: keep `e = 1 + f w`, then `w ↦ w + w e` and
`e ↦ e^2`. -/
theorem newton_neg_inv_error {f w e : Int} (h : e = 1 + f * w) : e ^ 2 = 1 + f * (w + w * e) := by
  subst h; ring

/-- `-f` is `-1/f` modulo 8. -/
theorem neg_inv_start_three {f : Int} (ho : f % 2 = 1) : (2 : Int) ^ 3 ∣ -f * f + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, f = 2 * a + 1 := ⟨f / 2, by omega⟩
  obtain ⟨b, hb⟩ := Int.even_mul_succ_self a
  exact ⟨-b, by linear_combination (-4) * hb⟩

-- An instance: a group of 5 steps on `(f0, g0) = (11, 7)` with the mark `2^8 2^5`.
example : run halfDelta ⟨0, 11, 7 + 2 ^ 8 * 2 ^ 5⟩ 5 = ⟨1, -1 + 2 ^ 8 * 8, -1 + 2 ^ 8 * (-3)⟩ ∧
    run halfDelta ⟨0, 11, 7⟩ 5 = ⟨1, -1, -1⟩ ∧ mat halfDelta ⟨0, 11, 7⟩ 5 = ⟨-8, 8, -1, -3⟩ := by decide

end NistP.Inversion
