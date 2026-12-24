import Refine.MoulinCore.Statement.Readings.Fields
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
open Common Shared.Gauss Moulin Moulin.Proof MoulinMajority
/-! # Parameter sets, offsets and the factors of the statistic -/
noncomputable section
namespace Refine.Moulin
open Rust moulin_core Aeneas Aeneas.Std
/-- An entry of a pair. -/
def at2 {α : Type} (x : Array α 2#usize) (i : Fin 2) : α := x.val.get ⟨i.val, by have := i.isLt; simp [x.property]; omega⟩
/-- A parameter set holds the constants of the row of k: scales, lifts, caps, window, margin and dithers. -/
def ClassReads (c : params.Params) (k : Proof.Class) : Prop :=
  (at2 c.scales 0).val = k.row.sc1 ∧ (at2 c.scales 1).val = k.row.sc2 ∧
  (at2 c.lifts 0).val = k.row.lift1 ∧ (at2 c.lifts 1).val = k.row.lift2 ∧
  (at2 c.caps 0).val = k.row.cap0 ∧ (at2 c.caps 1).val = k.row.cap1 ∧
  (at2 c.window 0).val = k.row.wlo ∧ (at2 c.window 1).val = k.row.whi ∧
  c.margin.val = k.row.near ∧
  ((at2 c.dithers 0).draws.val, (at2 c.dithers 0).extra.val) = k.row.d1 ∧
  ((at2 c.dithers 1).draws.val, (at2 c.dithers 1).extra.val) = k.row.d2
namespace Steer
open Classical Shared.Games
open Shared.Gauss (conj)
section
variable {T : Type} [Inhabited T]
/-- The list has n entries, and entry k meets P k. -/
def Filled (P : ℕ → T → Prop) (n : ℕ) (l : List T) : Prop := l.length = n ∧ ∀ k < n, P k l[k]!
end
/-- The words l hold the phases P, up to multiples of 2^14. -/
def Phased (l : List U16) (P : Digits) : Prop :=
  Filled (fun k (x : U16) => ∀ h : k < 6 * 256, (x.val : ZMod (2 ^ 14)) = P ⟨k, h⟩) 1536 l
/-- The table holds the phases of columns 0 and 1 of A. -/
def TableIs (t : pick.OffsetTable) (A : Mat) : Prop :=
  Filled (fun k (r : Array U16 768#usize) => ∀ n < 768,
    (r.val[n]!).val = (row (A (.ofNat 6 k) (.ofNat 5 (k / 6))) n).val) 12 t.rows.val
section
variable (r : Row) (H : Bytes → Out) (A : Mat) (mu : Bytes) (wt : Digits)
/-- The commitment hash and the challenge under the offset of rank j. -/
def tildeAt (j : Fin 16) : Bytes := take 48 (H (points r A mu wt j))
def chalAt (j : Fin 16) : Chal := sampleInBall (H (tildeAt r H A mu wt j))
/-- The first of the 16 best offsets whose challenge passes the filter. -/
def steerOf : Option Pick :=
  (first (chalAt r H A mu wt)).map fun j => ⟨least r A wt j, tildeAt r H A mu wt j, chalAt r H A mu wt j⟩
/-- Offset number k over the integers. -/
def shiftInt (k : Fin 8192) : Vec 5 ℤ := fun p =>
  if p.val = k.val % 256 then (if k.val % 512 < 256 then 1 else -1) else if p.val = 256 + k.val / 512 then 1 else 0
end
/-- The value p holds the offset, the high bits, the commitment hash, the challenge and its product with its conjugate. -/
def PickIs (A : Mat) (P : Digits) (p : pick.Pick) (y : Pick) : Prop :=
  p.offset.val = y.k.val ∧ Below 16 p.w1.val (bucket (moved A P y.k)) ∧ Rust.bytes p.ctilde.val = y.ct ∧ IntsAre p.c.val y.c ∧
    IntsAre p.cc.val (times y.c (conj y.c))
end Steer
namespace Gate
open Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
/-- The scales and the window of a parameter set are those of the row. -/
def RowIs (k : params.Params) (r : Row) : Prop :=
  IntsAre k.scales.val ![(r.sc1 : ℤ), r.sc2] ∧ nats k.window.val = [r.wlo, r.whi]
/-- The factors on the slots of the correlation and on the autocorrelation. -/
def onCross (c : Chal) (k : ℕ) : Fp := -12 * (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k)
def onGram (c : Chal) (k : ℕ) : Fp := (-12 * (if k = 0 then 1 else 2) * nth (times c (conj c)) k : ℤ)
/-- The factor of the statistic on each of the 3,201 values that it reads. -/
def factor (r : Row) (c : Chal) (d : ℕ → Fp) (n : ℕ) : Fp :=
  if n < 2816 then onCross c (n % 256) * scaleOf r (n / 256) * slot d (n / 256) (255 - n % 256)
  else if n < 3072 then onCross c (n - 2816) else if n < 3200 then onGram c (n - 3072) else 1
/-- The factor from the stored Gram values to the scaled ones. -/
def gramScale (g : statistic.Gram) (r : Row) : Fp := match g with | .Scaled => 1 | .ScaleFree => (r.sc1 : Fp) ^ 2
end Gate
end Refine.Moulin
