import Refine.Pingo.Statement.Values
import Rust.Pingo.Funs
import JointTest.Statement.Steer
/-! # What the arrays of steer hold -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

abbrev Place6 := Fin (6 * 256)
abbrev Near := Std.Array (I32 × Usize × Usize) 6#usize
/-- The row (-a, a, -a). -/
def ext (a : ℕ → ℤ) (n : ℕ) : ℤ := if n < 256 then -a n else if n < 512 then a (n - 256) else -a (n - 512)
/-- Row k of a vector. -/
def row (v : Common.Vec 6 ℤ) (k i : ℕ) : ℤ := if h : k * 256 + i < 6 * 256 then v ⟨k * 256 + i, h⟩ else 0
def LowRows (T : steer.Table) (t : Common.Vec 6 ℤ) (dev : ℕ) : Prop := T.low.length = 6 ∧ T.reach.val = (dev : ℤ) * 24 / 10 ∧
  ∀ k < 6, ∀ n < 768, ((T.low.val[k]!).val[n]!).val = ext (row t k) n
def LowIs (low : Std.Array (Std.Array I32 256#usize) 6#usize) (lo : Common.Vec 6 ℤ) : Prop :=
  ∀ x : Place6, ((low.val[x.val / 256]!).val[x.val % 256]!).val = lo x
def HighIs (high : List (Std.Array U32 256#usize)) (hi : Common.Vec 6 (ZMod 16)) : Prop :=
  high.length = 6 ∧ ∀ x : Place6, ((high[x.val / 256]!).val[x.val % 256]!).val = (hi x).val
def NearIs (near : Near) (N : Fin 6 ↪ Place6) : Prop :=
  ∀ n : Fin 6, (near.val[n.val]!).2.1.val = (N n).val / 256 ∧ (near.val[n.val]!).2.2.val = (N n).val % 256
def OtherIs (other : Std.Array U32 6#usize) (hi : Common.Vec 6 (ZMod 16)) (lo : Common.Vec 6 ℤ) (N : Fin 6 ↪ Place6) : Prop :=
  ∀ n : Fin 6, (other.val[n.val]!).val = (hi (N n) + if 0 ≤ lo (N n) then 1 else -1).val
/-- The move of choice j. -/
def moveOf (N : Fin 6 ↪ Place6) (lo : Common.Vec 6 ℤ) (j : ℕ) (i : Place6) : ℤ :=
  if ∃ n, N n = i ∧ j.testBit n then (if 0 ≤ lo i then 1 else -1) else 0
def WordsAre (input : List Lanes) (m : ℕ → Bytes) : Prop := ∀ l < 4, m l = input.flatMap fun w => le 8 (w.val[l]!).val

end Ch

end Refine.Pingo
