import NistP.Formulas.Schedules
import NistP.Formulas.RoundsSound

/-!
# Longer windows from shorter ones

The program `dbl2-alternating-11m6s` makes two doublings in five rounds of four and returns its result in the
coordinates that it takes. Run `j` times before a window that starts from these coordinates, it multiplies the
accumulator by `4 ^ j` and adds `5 j` rounds. With the windows for `8 R + T` and `16 R + T` this gives `2 ^ k R + T`
for every `k ≥ 3`: in `⌈5 k / 2⌉ + 2` rounds for any `a`, and in one round less for odd `k` and `a = -3`.
-/
namespace NistP

namespace Rounds
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

theorem known_le_append (S : Set R) (rs rs' : List (List (Op R))) : known k S rs ≤ known k S (rs ++ rs') := by
  refine Submodule.span_mono (Set.union_subset_union_right _ ?_)
  rintro x ⟨op, hop, e⟩
  exact ⟨op, by simp only [List.flatten_append, List.mem_append]; exact .inl hop, e⟩

theorem known_le_of_known {S S' : Set R} {rs : List (List (Op R))} (h : ∀ x ∈ S', x ∈ known k S rs)
    (rs' : List (List (Op R))) : known k S' rs' ≤ known k S (rs ++ rs') := by
  refine Submodule.span_le.2 ?_
  rintro x ((rfl | hx) | ⟨op, hop, e⟩)
  · exact Submodule.subset_span (.inl (.inl rfl))
  · exact known_le_append S rs rs' (h x hx)
  · exact Submodule.subset_span (.inr ⟨op, by simp only [List.flatten_append, List.mem_append]; exact .inr hop, e⟩)

/-- A run whose inputs are known after another run can follow it. -/
theorem IsRun.append {w m q m' q' : ℕ} {S S' : Set R} {rs rs' : List (List (Op R))} (h : IsRun k w m q S rs)
    (h' : IsRun k w m' q' S' rs') (hS : ∀ x ∈ S', x ∈ known k S rs) : IsRun k w (m + m') (q + q') S (rs ++ rs') := by
  refine ⟨fun r hr => (List.mem_append.1 hr).elim (h.width r) (h'.width r), fun i hi op hop a ha => ?_, ?_, ?_⟩
  · by_cases hlt : i < rs.length
    · rw [List.getElem_append_left hlt] at hop
      rw [List.take_append_of_le_length hlt.le]
      exact h.ready i hlt op hop a ha
    · have hle : rs.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hle] at hop
      rw [List.take_append, List.take_of_length_le hle]
      exact known_le_of_known hS _ (h'.ready _ _ op hop a ha)
  · rw [List.flatten_append, List.countP_append, h.muls, h'.muls]
  · rw [List.flatten_append, List.countP_append, h.sqs, h'.sqs]

end Rounds

namespace Formulas.Windows
open Rounds

/-- The state after `j` turns of two doublings. -/
def doubled {R : Type*} [CommRing R] (j : ℕ) (st : List R) : List R := (dbl2_alternating_11m6s.prog.eval)^[j] st

theorem doubled_succ {R : Type*} [CommRing R] (j : ℕ) (st : List R) :
    doubled (j + 1) st = dbl2_alternating_11m6s.prog.eval (doubled j st) := Function.iterate_succ_apply' _ _ _

theorem length_doubled {R : Type*} [CommRing R] (j : ℕ) {st : List R} (h : st.length = 4) : (doubled j st).length = 4 := by
  cases j with
  | zero => exact h
  | succ j => rw [doubled_succ]; simp [Slp.eval, dbl2_alternating_11m6s.prog]

section Rounds
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

theorem doubled_rounds (S : Set R) {st : List R} (h : st.length = 4) (hS : ∀ x ∈ st, x ∈ S) (j : ℕ) :
    ∃ rs : List (List (Op R)), rs.length = 5 * j ∧ IsRun k 4 (11 * j) (6 * j) S rs ∧
      ∀ y ∈ doubled j st, y ∈ known k S rs := by
  induction j with
  | zero => exact ⟨[], rfl, ⟨by simp, by simp, rfl, rfl⟩, fun y hy => Submodule.subset_span (.inl (.inr (hS y hy)))⟩
  | succ j ih =>
    obtain ⟨rs, hl, hr, hk⟩ := ih
    obtain ⟨rs', hl', hr', hk'⟩ := fits_sound (k := k) dbl2_alternating_11m6s.rounds rfl (doubled j st) []
      (by rw [length_doubled j h]; rfl) rfl
    refine ⟨rs ++ rs', by rw [List.length_append, hl, hl']; rfl, hr.append hr' hk, fun y hy => ?_⟩
    rw [doubled_succ] at hy
    exact known_le_of_known hk _ (hk' y (by simpa using hy))

/-- STATUS: let `Schedule.fits` accept a program that stands alone, with four lanes. Then its results on the state after
`j` turns of two doublings and further inputs are known after `5 j` rounds more than its depth, with `11 j`
multiplications and `6 j` squarings more. -/
theorem after_doubled {s : Schedule} {p : Slp} {m q : ℕ} (h : s.fits p m q = true) (hl : s.loop = none)
    (hw : s.width = 4) (st fresh : List R) (cs : List k) (hst : st.length = 4)
    (hx : 4 + fresh.length + s.consts = p.nIn) (hc : cs.length = s.consts) (j : ℕ) :
    ∃ rs : List (List (Op R)), rs.length = 5 * j + s.depth ∧
      IsRun k 4 (11 * j + m) (6 * j + q) {x | x ∈ st ++ fresh} rs ∧
      ∀ y ∈ p.eval (doubled j st ++ fresh ++ cs.map (algebraMap k R)), y ∈ known k {x | x ∈ st ++ fresh} rs := by
  obtain ⟨rs, hl₁, hr, hk⟩ := doubled_rounds (k := k) {x | x ∈ st ++ fresh} hst
    (fun x hx => List.mem_append_left _ hx) j
  obtain ⟨rs', hl₂, hr', hk'⟩ := fits_sound h hl (doubled j st ++ fresh) cs
    (by rw [List.length_append, length_doubled j hst]; exact hx) hc
  have hS : ∀ x ∈ {x | x ∈ doubled j st ++ fresh}, x ∈ known k {x | x ∈ st ++ fresh} rs := fun x hx =>
    (List.mem_append.1 hx).elim (hk x) fun hx => Submodule.subset_span (.inl (.inr (List.mem_append_right _ hx)))
  exact ⟨rs ++ rs', by rw [List.length_append, hl₁, hl₂], hr.append (hw ▸ hr') hS,
    fun y hy => known_le_of_known hS _ (hk' y hy)⟩

/-- STATUS: the program of `even_correct` takes `5 j + 12` rounds of four; for `256 R + T` (`j = 2`) that is 22. -/
theorem even_rounds (X N Z L x y : R) (j : ℕ) :
    ∃ rs : List (List (Op R)), rs.length = 5 * j + 12 ∧
      IsRun k 4 (11 * j + 29) (6 * j + 18) {v | v ∈ [X, N, Z, L, x, y]} rs ∧
      ∀ v ∈ win16_add_12r4.prog.eval (doubled j [X, N, Z, L] ++ [x, y]), v ∈ known k {v | v ∈ [X, N, Z, L, x, y]} rs := by
  simpa using after_doubled (k := k) win16_add_12r4.rounds rfl rfl [X, N, Z, L] [x, y] [] rfl rfl rfl j

/-- STATUS: the program of `odd_correct` takes `5 j + 10` rounds of four. -/
theorem odd_rounds (X N Z L x y : R) (j : ℕ) :
    ∃ rs : List (List (Op R)), rs.length = 5 * j + 10 ∧
      IsRun k 4 (11 * j + 23) (6 * j + 16) {v | v ∈ [X, N, Z, L, x, y]} rs ∧
      ∀ v ∈ win8_add_10r4_twice.prog.eval (doubled j [X, N, Z, L] ++ [x, y]),
        v ∈ known k {v | v ∈ [X, N, Z, L, x, y]} rs := by
  simpa using after_doubled (k := k) win8_add_10r4_twice.rounds rfl rfl [X, N, Z, L] [x, y] [] rfl rfl rfl j

/-- STATUS: the program of `odd_correct_a3` takes `5 j + 9` rounds of four; its last input is a constant (1/2). -/
theorem odd_rounds_a3 (X N Z L x n : R) (half : k) (j : ℕ) :
    ∃ rs : List (List (Op R)), rs.length = 5 * j + 9 ∧
      IsRun k 4 (11 * j + 28) (6 * j + 8) {v | v ∈ [X, N, Z, L, x, n]} rs ∧
      ∀ v ∈ win8_add_9r4.prog.eval (doubled j [X, N, Z, L] ++ [x, n, algebraMap k R half]),
        v ∈ known k {v | v ∈ [X, N, Z, L, x, n]} rs := by
  simpa using after_doubled (k := k) win8_add_9r4.rounds rfl rfl [X, N, Z, L] [x, n] [half] rfl rfl rfl j

end Rounds

section Points
variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

private theorem four {α : Type*} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- STATUS: `j` turns of two doublings take `R` to `4 ^ j R`, if that is not the point at infinity. -/
theorem doubled_correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b X N Z L : 𝔽} {R : Pt a b}
    (π_R : Rep.jacL R X N Z L) (j : ℕ) (ξ : (4 ^ j : ℤ) • R ≠ 0) :
    ∃ X' N' Z' L', doubled j [X, N, Z, L] = [X', N', Z', L'] ∧ Rep.jacL ((4 ^ j : ℤ) • R : Pt a b) X' N' Z' L' := by
  induction j with
  | zero => exact ⟨X, N, Z, L, rfl, by simpa using π_R⟩
  | succ j ih =>
    have e : (4 ^ (j + 1) : ℤ) • R = (4 : ℤ) • (4 ^ j : ℤ) • R := by rw [pow_succ', mul_zsmul]
    rw [e] at ξ ⊢
    obtain ⟨X₁, N₁, Z₁, L₁, e₁, π₁⟩ := ih fun h => ξ (by rw [h, zsmul_zero])
    obtain ⟨X', N', Z', L', e'⟩ := four (length_doubled (j + 1) (st := [X, N, Z, L]) rfl)
    exact ⟨X', N', Z', L', e', dbl2_alternating_11m6s.correct h₂ h₃ π₁ (by rw [← e₁, ← doubled_succ, e']) ξ⟩

/-- STATUS: on any curve, `j` turns of two doublings and then `win16-add-12r4` give `16 Q + T` for `Q = 4 ^ j R`,
unless `8 Q` is the point at infinity or `± T`, or the result is the point at infinity. -/
theorem even_correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b X N Z L x y X' N' Z' L' : 𝔽} {R T Q : Pt a b} {j : ℕ}
    (π_R : Rep.jacL R X N Z L) (π_T : Rep.aff T x y) (hQ : Q = (4 ^ j : ℤ) • R)
    (ε : win16_add_12r4.prog.eval (doubled j [X, N, Z, L] ++ [x, y]) = [X', N', Z', L'])
    (ξ_0 : (8 : ℤ) • Q ≠ 0) (ξ_1 : (8 : ℤ) • Q ≠ T) (ξ_2 : (8 : ℤ) • Q ≠ -T) (ξ_3 : (16 : ℤ) • Q ≠ -T) :
    Rep.jacL ((16 : ℤ) • Q + T : Pt a b) X' N' Z' L' := by
  obtain ⟨_, _, _, _, e, π⟩ := doubled_correct h₂ h₃ π_R j fun h => ξ_0 (by rw [hQ, h, zsmul_zero])
  rw [e] at ε
  exact win16_add_12r4.correct h₂ h₃ (hQ ▸ π) π_T ε ξ_0 ξ_1 ξ_2 ξ_3

/-- STATUS: on any curve, `j` turns of two doublings and then `win8-add-10r4-twice` give `8 Q + T` for `Q = 4 ^ j R`,
unless `4 Q` is the point at infinity or `± T`, or the result is the point at infinity. -/
theorem odd_correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b X N Z L x y X' N' Z' L' : 𝔽} {R T Q : Pt a b} {j : ℕ}
    (π_R : Rep.jacL R X N Z L) (π_T : Rep.aff T x y) (hQ : Q = (4 ^ j : ℤ) • R)
    (ε : win8_add_10r4_twice.prog.eval (doubled j [X, N, Z, L] ++ [x, y]) = [X', N', Z', L'])
    (ξ_0 : (4 : ℤ) • Q ≠ 0) (ξ_1 : (4 : ℤ) • Q ≠ T) (ξ_2 : (4 : ℤ) • Q ≠ -T) (ξ_3 : (8 : ℤ) • Q + T ≠ 0) :
    Rep.jacL ((8 : ℤ) • Q + T : Pt a b) X' N' Z' L' := by
  obtain ⟨_, _, _, _, e, π⟩ := doubled_correct h₂ h₃ π_R j fun h => ξ_0 (by rw [hQ, h, zsmul_zero])
  rw [e] at ε
  exact win8_add_10r4_twice.correct h₂ h₃ (hQ ▸ π) π_T ε ξ_0 ξ_1 ξ_2 ξ_3

/-- STATUS: for `a = -3`, `j` turns of two doublings and then `win8-add-9r4` give `8 Q + T` for `Q = 4 ^ j R`,
unless `4 Q` is the point at infinity or `T`, or the result is the point at infinity. -/
theorem odd_correct_a3 (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {b X N Z L x n half X' N' Z' L' : 𝔽}
    (ε_half : 2 * half = 1) {R T Q : Pt (-3 : 𝔽) b} {j : ℕ}
    (π_R : Rep.jacL R X N Z L) (π_T : Rep.affN T x n) (hQ : Q = (4 ^ j : ℤ) • R)
    (ε : win8_add_9r4.prog.eval (doubled j [X, N, Z, L] ++ [x, n, half]) = [X', N', Z', L'])
    (ξ_0 : (4 : ℤ) • Q ≠ 0) (ξ_1 : T ≠ (4 : ℤ) • Q) (ξ_2 : T ≠ (-8 : ℤ) • Q) :
    Rep.jacL ((8 : ℤ) • Q + T : Pt (-3 : 𝔽) b) X' N' Z' L' := by
  obtain ⟨_, _, _, _, e, π⟩ := doubled_correct h₂ h₃ π_R j fun h => ξ_0 (by rw [hQ, h, zsmul_zero])
  rw [e] at ε
  exact win8_add_9r4.correct h₂ h₃ ε_half (hQ ▸ π) π_T ε ξ_0 ξ_1 ξ_2

end Points

end Formulas.Windows
end NistP
