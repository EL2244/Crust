import NistP.Models.Vartime.P521Ifma256
import NistP.Models.Vartime.P521Witnesses
import NistP.Models.Link.Kernel
/-!
# P-521, IFMA on 256-bit registers: a model of `±[u]A ± [w]B + Q`, after the comb, as a function

The steps are in `half256.net`.
-/
set_option maxRecDepth 100000

namespace NistP.Models.Vartime.P521Ifma256.Model
open NistP.Link NistP.Arith.Net
open NistP.Models.P521Ifma512 (pick16 pick2)

net_file file "half256.net"

def lines : List FStep := file.headD []

def progs : List (Nat × Slp) :=
  [(1, ⟨3, [.add (.mul (.var 0) (.var 1)) (.var 2)], [3]⟩), (2, ⟨2, [.add (.sq (.var 0)) (.var 1)], [2]⟩),
    (3, Formulas.dbl_uvf_frame.prog), (4, Formulas.madd_uvf_frame.prog),
    (5, ⟨3, [.const 1, .smul 3 (.var 0), .add (.sq (.var 1)) (.smul 3 (.var 2))], [0, 1, 3, 4, 0, 5]⟩)]

def half : Code := { steps := lines.dropLast, res := (lines.getLastD default).args, progs := progs, extra := [] }

def stage (id : Nat) (a : List P521.F) : List P521.F :=
  match progs.lookup id with
  | some p => p.eval a
  | none =>
    if id = 0 then (List.range 224).map fun j =>
      (wordVal (signsOf (a.getD 2 0).val) (joined (a.getD 0 0).val (a.getD 1 0).val) j : P521.F)
    else if id = pick16 then [a.tail.getD (((a.headD 0).val >>> 0) % 2 ^ 4) 0]
    else [a.tail.getD (((a.headD 0).val >>> 63) % 2 ^ 1) 0]

def width (id : Nat) : Nat :=
  match progs.lookup id with
  | some p => p.outs.length
  | none => if id = 0 then 224 else 1

/-- `X, Y, Z` from the ten inputs. -/
def coreHalf (a : List P521.F) : List P521.F := evalNet stage half.steps half.res a

theorem stage_width (id : Nat) (a : List P521.F) : (stage id a).length = width id := by
  unfold stage width
  split
  · simp [Slp.eval]
  · split_ifs <;> simp

theorem stages : Stages half fun id a b => stage id a = b where
  progs := List.forall_iff_forall_mem.1 ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h⟩
  pick16 _ _ h := h.symm
  pick2 _ _ h := h.symm
  words _ _ _ _ _ _ h := h.symm

for_replay half_sound

theorem half_ok : (checkAll.replay half && netOk width half.steps 10) = true := by link_replay

/-- STATUS: P-521, IFMA-256 design, variable time: the function `coreHalf` gives `Z = 0` or Jacobian coordinates of `Q ± u A ± w B`, for odd
`u, w < 2 ^ 265` and finite points; `Q` is an input, and a term is subtracted where bit 0 (for `u`) or 1 (for `w`) of the last input
is set. -/
theorem coreHalf_correct {u w xa ya xb yb X Y Z n : P521.F} (hu : Short u.val) (hw : Short w.val) {A B Q : P521.Point}
    (hA : IsAff A xa ya) (hB : IsAff B xb yb) (hQ : Rep.jac Q X Y Z)
    (hz : (coreHalf [u, w, xa, ya, xb, yb, X, Y, Z, n]).getD 2 0 ≠ 0) :
    uncurry 3 (Rep.jac (Q + ((sgn (n.val.testBit 0) * u.val) • A + (sgn (n.val.testBit 1) * w.val) • B)))
      (coreHalf [u, w, xa, ya, xb, yb, X, Y, Z, n]) :=
  have h := Bool.and_eq_true_iff.1 half_ok
  half_sound.replay h.1 rfl stages (rel_evalNet stage_width h.2) hu hw hA hB hQ hz

open Witnesses in
/-- On one input for each pair of signs the result has `Z ≠ 0` and is the point that affine arithmetic gives (native evaluation). -/
theorem witness : ((List.range 4).all fun n =>
    let u : ℕ := 7 ^ 94
    let w : ℕ := 11 ^ 70
    let q := multiple (13 ^ 100)
    let r := coreHalf [u, w, (multiple a).1, (multiple a).2, (multiple b).1, (multiple b).2, 25 * q.1, 125 * q.2, 5, n]
    gives (13 ^ 100 + sgn (n.testBit 0) * u * a + sgn (n.testBit 1) * w * b) (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)) = true := by
  native_decide

end NistP.Models.Vartime.P521Ifma256.Model
