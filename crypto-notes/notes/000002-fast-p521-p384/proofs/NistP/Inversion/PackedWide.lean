import NistP.Inversion.InverseWord

/-!
# A group of 31 steps in two words

With the negative mark `-2^63` in `g`, the registers of `halvedStep` hold 31 low bits and one column of the matrix.
-/
namespace NistP.Inversion

/-- STATUS: For odd `f`: after 31 repetitions of the twelve-operation step from the low 31 bits of `f` and `g`
with the mark `-2^63` beside `g`, a rounding shift of each register gives `v` and `-r`, and what is left is
`(-f' - 1)/2` and `g'` for the results `f', g'` of the run on the low bits alone (`|y| + 31 ≤ 2^62`). -/
theorem halved_fields_31 (s : State) (ho : s.f % 2 = 1) (hy : |s.y| + 31 ≤ 2 ^ 62) :
    let w := Nat.repeat halvedStep 31 (halvedRegs ⟨s.y, s.f % 2 ^ 31, s.g % 2 ^ 31 - 2 ^ 63⟩)
    let T := mat halfDelta s 31
    let t := run halfDelta (s.low 31) 31
    sar (w.a + word (2 ^ 30)) 31 = word T.v ∧ sar (w.g + word (2 ^ 31)) 32 = word (-T.r) ∧
    w.a - word (2 ^ 31 * T.v) = word ((-t.f - 1) / 2) ∧ w.g + word (2 ^ 32 * T.r) = word t.g ∧
    w.c = word (-((run halfDelta s 31).y + 1)) := by
  intro w T t
  have o0 := s.low_odd ho (N := 31) (by norm_num)
  have fits : State.Fits (2 ^ 63) ⟨s.y, s.f % 2 ^ 31, s.g % 2 ^ 31 - 2 ^ 63⟩ := by
    simp only [State.Fits]; omega
  have ew : w = _ := halved_run fits 31 (by simpa using hy)
  have ep := run_packed halfDelta (s.low 31) o0 31 (-2 ^ 32)
  obtain ⟨em, ey⟩ := mat_low halfDelta s ho 31
  rw [em, ey] at ep
  rw [show (⟨s.y, s.f % 2 ^ 31, s.g % 2 ^ 31 - 2 ^ 63⟩ : State) =
    ⟨(s.low 31).y, (s.low 31).f, (s.low 31).g + -2 ^ 32 * 2 ^ 31⟩ by
      simp only [State.low, State.mk.injEq, true_and]; ring, ep] at ew
  obtain ⟨z1, z2⟩ := run_low_abs_lt halfDelta s ho (N := 31) (by norm_num) 31
  have zo := run_odd halfDelta _ o0 31
  obtain ⟨n1, -⟩ := mat_rowsLe halfDelta s 31
  obtain ⟨-, n2⟩ := mat_abs_qr_lt halfDelta s 30
  have u0 := abs_nonneg (mat halfDelta s 31).u
  have v1 : |T.v| ≤ 2 ^ 31 := by simp only [T]; omega
  have r1 : |T.r| < 2 ^ 31 := n2
  change |t.f| < _ at z1
  change |t.g| < _ at z2
  change t.f % 2 = 1 at zo
  change w = halvedRegs ⟨_, t.f + -2 ^ 32 * T.v, t.g + -2 ^ 32 * T.r⟩ at ew
  rw [abs_le] at v1
  rw [abs_lt] at r1 z1 z2
  rw [ew]
  simp only [halvedRegs]
  clear_value T t
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  · rw [word_add, sar_word (by omega) (by omega)]; congr 1; omega
  · rw [word_sub]; congr 1; omega
  · rw [word_add]; congr 1; omega

-- The largest entry, `v = 2^31`, arises from one exchange at the first step.
example : (mat halfDelta (start 1 1) 31).v = 2 ^ 31 := by decide +kernel

end NistP.Inversion
