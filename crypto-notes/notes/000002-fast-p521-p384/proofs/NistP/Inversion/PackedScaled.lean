import NistP.Inversion.InverseWord

/-!
# The end of a group for the steps that select by `bzhi`, for any rule and any length up to 27

The registers hold `64 F` and `128 G + e` for the packed integers `F = f0`, `G = g0 + 2^a 2^N`,
where `f0, g0` are the low `N` bits of `f, g`.
The fields are apart if `a ≥ N + 1` and the words do not overflow if `a + N ≤ 55`; so `N ≤ 27`.
-/
namespace NistP.Inversion

/-- The low `N` bits with the mark `2^a 2^N`. -/
def State.packed (N a : Nat) (s : State) : State := ⟨s.y, s.f % 2 ^ N, s.g % 2 ^ N + 2 ^ a * 2 ^ N⟩

theorem State.packed_fits {N a : Nat} (h1 : 1 ≤ N) (ha : N + 1 ≤ a) (ha' : a + N ≤ 55) (s : State)
    (ho : s.f % 2 = 1) : (s.packed N a).Fits (2 ^ 56) := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 s.f
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  have p1 : (2 : Int) ^ N ≤ 2 ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p2 : (2 : Int) ^ a * 2 ^ N ≤ 2 ^ 55 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) ha'
  have p3 : (0 : Int) < 2 ^ a * 2 ^ N := by positivity
  simp only [State.Fits, State.packed]; omega

/-- STATUS: For odd `f`, `N ≥ 1`, every rule and every step form with registers `64 F` and `128 G + e`: after a
group of `N` steps from the packed low bits (`N + 1 ≤ a`, `a + N ≤ 55`, so `N ≤ 27`), a rounding
shift of each register gives `v` and `r`, and what is left is `64 f'` and `64 g'` for the results
`f', g'` of the run on the low bits alone. -/
theorem scaled_fields (r : Rule) {N a : Nat} (h1 : 1 ≤ N) (ha : N + 1 ≤ a) (ha' : a + N ≤ 55)
    (s : State) (ho : s.f % 2 = 1) {γ : Type} {w : Regs γ}
    (h : ScaledRep w (run r (s.packed N a) N)) :
    sar (w.a + word (2 ^ (a + 5))) (a + 6) = word (mat r s N).v ∧
    sar (w.g + word (2 ^ (a + 6))) (a + 7) = word (mat r s N).r ∧
    w.a - word (mat r s N).v <<< (a + 6) = word (64 * (run r (s.low N) N).f) ∧
    sar w.g 1 - word (mat r s N).r <<< (a + 6) = word (64 * (run r (s.low N) N).g) ∧
    (run r (s.packed N a) N).y = (run r s N).y := by
  have o0 := s.low_odd ho h1
  have ep : run r (s.packed N a) N = _ := run_packed r (s.low N) o0 N (2 ^ a)
  obtain ⟨em, ey⟩ := mat_low r s ho N
  obtain ⟨z1, z2⟩ := run_low_abs_lt r s ho h1 N
  obtain ⟨n1, n2⟩ := mat_rowsLe r s N
  rw [ep, em] at h ⊢
  obtain ⟨ea, eg⟩ := h
  generalize mat r s N = T at *
  generalize run r (s.low N) N = t at *
  have p1 : (2 : Int) ^ (N + 1) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have p2 : (2 : Int) ^ a * 2 ^ N ≤ 2 ^ 55 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) ha'
  have p3 : (2 : Int) ^ a ≤ 2 ^ 54 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p4 : (2 : Int) ^ N ≤ 2 ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
  have A0 : (0 : Int) < 2 ^ a := by positivity
  have u0 := abs_nonneg T.u; have q0 := abs_nonneg T.q
  have v1 : |2 ^ a * T.v| ≤ 2 ^ 55 := by rw [abs_mul, abs_of_pos A0]; nlinarith
  have r1 : |2 ^ a * T.r| ≤ 2 ^ 55 := by rw [abs_mul, abs_of_pos A0]; nlinarith
  rw [abs_le] at v1 r1
  rw [abs_lt] at z1 z2
  rw [pow_succ] at p1
  have e5 : (2 : Int) ^ (a + 5) = 32 * 2 ^ a := by ring
  have e6 : (2 : Int) ^ (a + 6) = 64 * 2 ^ a := by ring
  have e7 : (2 : Int) ^ (a + 7) = 128 * 2 ^ a := by ring
  obtain ⟨e, e0, e1, eg⟩ : ∃ e : Int, 0 ≤ e ∧ e ≤ 1 ∧ w.g = word (128 * (t.g + 2 ^ a * T.r) + e) := by
    rcases eg with h | h
    exacts [⟨0, le_rfl, by norm_num, by simpa using h⟩, ⟨1, by norm_num, le_rfl, h⟩]
  simp only at ea
  refine ⟨?_, ?_, ?_, ?_, ey⟩
  · rw [ea, word_add, sar_word (by omega) (by omega),
      show 64 * (t.f + 2 ^ a * T.v) = 64 * t.f + 2 ^ (a + 6) * T.v by ring,
      field_high (by omega) (by omega)]
  · rw [eg, word_add, sar_word (by omega) (by omega),
      show 128 * (t.g + 2 ^ a * T.r) + e = (128 * t.g + e) + 2 ^ (a + 7) * T.r by ring,
      field_high (by omega) (by omega)]
  · rw [ea, word_shl, word_sub]; congr 1; ring
  · rw [eg, sar_one (by omega) (by omega), word_shl, word_sub,
      show (128 * (t.g + 2 ^ a * T.r) + e) / 2 = 64 * (t.g + 2 ^ a * T.r) by omega]
    congr 1; ring

-- The longest group: 27 steps with the mark `2^28 2^27`, that is `2^62` in the register of `g`.
example : let w := Nat.repeat tenStep 27 ⟨word (64 * 11), word (128 * 7 + 2 ^ 62), 0⟩
    sar (w.a + word (2 ^ 33)) 34 = word (mat halfDelta (start 11 7) 27).v := by decide +kernel

end NistP.Inversion
