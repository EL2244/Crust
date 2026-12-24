import NistP.Small.Scale.Free
/-! # Controls -/
namespace NistP.Small.Scale

/-- With the word w before the END of the last run -/
def ending (D : Dump) (w : ℕ) : Dump :=
  let k := ((D.writers.getD 3 []).zipIdx.filter (·.1 matches .run _)).getLastD default |>.2
  { D with writers := D.writers.modify 3 (·.modify k fun | .run p => .run (p.dropLast ++ [w, 0]) | e => e) }
def get (D : Dump) (e : ℕ) : ℕ := 10 + 2 ^ 16 * slot (t0 + 3) + 2 ^ 32 * (fieldAt + e * D.form.unit)

/-- the element one in T3 passes; F² of the scale, an element that holds nothing known, T2 itself, and T2 inverted as public are refused. -/
#control scale : [Dumps.ifma384, Dumps.neon521].all fun D => free (shown (ending D (get D 1))) &&
  ![get D 10, get D 590, 4 + 2 ^ 16 * slot (t0 + 3) + 2 ^ 32 * slot (t0 + 2) + 2 ^ 48 * slot 11, 7 + 2 ^ 8 * 23 + 2 ^ 16 * slot t0 + 2 ^ 32 * slot (t0 + 2)].any fun w => free (shown (ending D w))

end NistP.Small.Scale
