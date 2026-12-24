import NistP.Models.P521Ifma512.Mul
import NistP.Models.Link.Run
import NistP.Models.Link.NetFile
/-!
# P-521, IFMA on 512-bit registers: a model of `[k]P` as a function

The steps are in `mul.net`.  No code is tied to these models here.
-/
set_option maxRecDepth 100000

namespace NistP.Models.P521Ifma512.Model
open NistP.Link NistP.Arith.Net

net_file file "mul.net"

def lines : List FStep := file.headD []

/-- The same expression in eight lanes; operand `i` of lane `l` is input `8 i + l`. -/
def lanes (k : Nat) (f : (Nat → Expr) → Expr) : Slp :=
  ⟨8 * k, (List.range 8).map fun l => f fun i => .var (8 * i + l), List.range' (8 * k) 8⟩

/-- A program with its inputs taken from `n` elements and its results, numbered from `n` on, rearranged. -/
def arranged (p : Slp) (n : Nat) (ins : List Nat) (outs : List Expr) : Slp := (Chain.mk n [(p, ins.map .var)] outs).flat

def progs : List (Nat × Slp) :=
  [(0, ⟨2, [.smul 2 (.var 1)], [2, 0, 2, 0]⟩),
    (2, arranged Formulas.dbl_modified_third_4m4s.prog 4 [1, 0, 3, 2] ([5, 4, 7, 6, 5, 4].map .var)),
    (4, ⟨4, [.mul (.var 0) (.var 2), .mul (.var 1) (.var 3)], [4, 5]⟩),
    (6, lanes 3 fun a => .add (a 2) (.mul (a 0) (a 1))), (7, lanes 2 fun a => .add (a 1) (.sq (a 0))),
    (10, lanes 2 fun a => .add (.smul 3 (.sq (a 0))) (a 1)),
    (11, ⟨4, [.smul (-3 * half ^ 2) (.var 0), .smul (-half ^ 5) (.var 1),
      .smul 3 (.mul (.sub (.smul 2 (.var 3)) (.const 1)) (.var 2))], [4, 5, 6]⟩),
    (12, arranged Formulas.madd_ready_to_ahead_frame.prog 8 [0, 2, 4, 5, 1, 6, 7] ([8, 12, 9, 9, 10, 11].map .var)),
    (13, arranged Formulas.dbl_ahead_squares_frame.prog 6 [0, 2, 4, 5, 1] ([6, 10, 7, 7, 8, 9].map .var)),
    (14, arranged Formulas.madd_ready_last_frame.prog 8 [0, 2, 4, 5, 1, 6, 7] [.var 8, .smul 6 (.var 9), .var 10]),
    (15, ⟨4, [.smul 12 (.var 0), .smul 12 (.var 1), .mul (.var 3) (.var 2)], [4, 5, 6]⟩)]
where half : Int := (params521.p + 1) / 2

def mul : Code := { steps := lines.dropLast, res := (lines.getLastD default).args, progs := progs, extra := [] }

def stage (id : Nat) (a : List P521.F) : List P521.F :=
  match progs.lookup id with
  | some p => p.eval a
  | none =>
    let u := (a.headD 0).val
    if id = 1 then [((choose u).1 : P521.F), ((choose u).2.toNat : P521.F)]
    else if id = 3 then (List.range 280).map fun j => (steerVal (u / 2) j : P521.F)
    else if id = pick16 then [a.tail.getD ((u >>> 0) % 2 ^ 4) 0] else [a.tail.getD ((u >>> 63) % 2 ^ 1) 0]

def width (id : Nat) : Nat :=
  match progs.lookup id with
  | some p => p.outs.length
  | none => if id = 1 then 2 else if id = 3 then 280 else 1

/-- `X, Y, Z` from `k, x, y`. -/
def coreMul (k x y : P521.F) : List P521.F := evalNet stage mul.steps mul.res [k, x, y]

theorem stage_width (id : Nat) (a : List P521.F) : (stage id a).length = width id := by
  unfold stage width
  split
  · simp [Slp.eval]
  · simp only; split_ifs <;> simp

theorem stages : MulStages mul fun id a b => stage id a = b where
  progs := List.forall_iff_forall_mem.1 ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ h => h⟩
  odd _ _ h := h.symm
  digits _ _ h := h.symm
  pick16 _ _ h := h.symm
  pick2 _ _ h := h.symm

end NistP.Models.P521Ifma512.Model
