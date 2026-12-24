import NistP.Formulas.Slp
/-!
# P-384 in SVE lanes: the formulas of the ladder as programs

The state is `n t m Q s z`: at the scale `f`, with `Z = z f`, `m = 3 X`, `n = -2 Y` and
`n^2 + Q + 2 s - t^2` twice the tangent's numerator.
-/
namespace NistP.Models.P384Sve

/-- dbl-pairs-beside-2m6s: from a state to a state. -/
def dbl : Slp := ⟨6, [
  .sq (.var 0),                                                                    -- 6  g
  .sub (.sub (.sub (.sq (.var 1)) (.var 3)) (.smul 2 (.var 4))) (.var 6),          -- 7  A
  .sq (.var 7),                                                                    -- 8  Q'
  .sub (.mul (.var 2) (.smul 4 (.var 6))) (.var 8),                                -- 9  w
  .sub (.var 8) (.smul 2 (.var 9)),                                                -- 10 m'
  .sq (.var 9),                                                                    -- 11 s'
  .sub (.sub (.add (.var 11) (.var 8)) (.sq (.add (.var 9) (.var 7)))) (.smul 8 (.sq (.var 6))),   -- 12 n'
  .sub (.var 7) (.var 12),                                                         -- 13 t'
  .mul (.var 5) (.smul 2 (.var 0))],                                               -- 14 z'
  [12, 13, 10, 8, 11, 14]⟩

/-- dbl-pairs-last-3m4s: from a state to `n m z`. -/
def last : Slp := ⟨6, [
  .sq (.var 0),
  .sub (.sub (.sub (.sq (.var 1)) (.var 3)) (.smul 2 (.var 4))) (.var 6),
  .sq (.var 7),
  .sub (.mul (.var 2) (.smul 4 (.var 6))) (.var 8),
  .sub (.var 8) (.smul 2 (.var 9)),                                                -- 10 m'
  .sub (.neg (.mul (.smul 2 (.var 9)) (.var 7))) (.smul 8 (.sq (.var 6))),         -- 11 n'
  .mul (.var 5) (.smul 2 (.var 0))],                                               -- 12 z'
  [11, 10, 12]⟩

/-- madd-pairs-beside-9m3s: from `n m z xe ne` to a state. -/
def add : Slp := ⟨5, [
  .sq (.var 2),                                                                    -- 5  zz
  .sub (.mul (.var 3) (.var 5)) (.var 1),                                          -- 6  h
  .sub (.mul (.var 5) (.mul (.var 4) (.var 2))) (.smul 9 (.var 0)),                -- 7  r
  .sq (.var 6),                                                                    -- 8  I
  .sq (.var 7),                                                                    -- 9  Q'
  .mul (.smul 12 (.var 8)) (.var 6),                                               -- 10 J
  .sub (.mul (.smul 12 (.var 8)) (.add (.var 6) (.smul 3 (.var 1)))) (.var 9),     -- 11 D
  .sub (.sub (.var 9) (.var 10)) (.smul 2 (.var 11)),                              -- 12 m'
  .mul (.var 11) (.add (.var 11) (.var 10)),                                       -- 13 s'
  .sub (.mul (.smul 18 (.var 0)) (.var 10)) (.mul (.smul 2 (.var 7)) (.var 11)),   -- 14 n'
  .sub (.var 14) (.var 7),                                                         -- 15 t'
  .mul (.var 2) (.smul 6 (.var 6))],                                               -- 16 z'
  [14, 15, 12, 9, 13, 16]⟩

/-- pairs-beside-start: from `xe ne f z` to a state, for `z = 3`. -/
def start : Slp := ⟨4, [
  .sq (.var 2),                                                                    -- 4 ff
  .smul (-3) (.var 1),                                                             -- 5 n
  .smul 9 (.var 0),                                                                -- 6 m
  .sub (.mul (.smul 6 (.var 0)) (.var 6)) (.mul (.var 4) (.smul 486 (.var 4))),    -- 7 Q
  .const 0],                                                                       -- 8 s
  [5, 5, 6, 7, 8, 3]⟩

/-- From `n m z f b` to Jacobian coordinates of minus the state's point, or for `b = 1` of the point. -/
def finish : Slp := ⟨5, [
  .smul 12 (.var 1),
  .mul (.smul 108 (.var 0)) (.sub (.const 1) (.smul 2 (.var 4))),
  .mul (.var 2) (.smul 6 (.var 3))],
  [5, 6, 7]⟩

/-- The multiple of the point in slot `i` of the table is `2 (order i) + 1`. -/
def order : List Nat := [0, 1, 3, 2, 6, 5, 7, 4, 12, 11, 13, 10, 14, 9, 15, 8, 24, 23, 25, 22, 26, 21, 27, 20, 28, 19, 29, 18, 30, 17, 31, 16]

/-- The slot that holds `(2 j + 1) P`. -/
def slot (j : Nat) : Nat := order.idxOf j

end NistP.Models.P384Sve
