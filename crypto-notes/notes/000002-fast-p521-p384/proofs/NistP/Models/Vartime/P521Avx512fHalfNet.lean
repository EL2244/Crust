import NistP.Models.Vartime.P521Avx512fHalf
import NistP.Models.Link.Run
import NistP.Models.Link.NetFile
/-!
# P-521, AVX-512F design: a model of `[u]A + [w]B + [t]G`, after the recoding, as a function

The steps are in `half.net`.  The table is indexed by the multiple of `G`, not by its place in the stored tables.
`P521Witnesses` has an example with `Z ≠ 0`.
-/
set_option maxRecDepth 100000

namespace NistP.Models.Vartime.P521Avx512f.Model
open NistP.Link NistP.Arith.Net

net_file file "half.net"

def lines : List FStep := file.headD []

/-- Four doublings, every second one scaled by two, and `2 R + T`; on `N, X, L, Z, x, y`. -/
def window : Slp :=
  let scaled := fun (b : Nat) => [Expr.smul 4 (.var b), .smul 8 (.var (b + 1)), .smul 2 (.var (b + 2)), .smul 16 (.var (b + 3))]
  (Chain.mk 6 [(Formulas.window_double_frame.prog, [1, 0, 3, 2].map .var),
    (Formulas.window_double_even_frame.prog, [6, 7, 8, 9].map .var),
    (Formulas.window_double_frame.prog, scaled 10), (Formulas.window_double_even_frame.prog, [14, 15, 16, 17].map .var),
    (Formulas.window_twice_plus_frame.prog, [.smul 4 (.var 18), .smul 4 (.var 19), .smul 2 (.var 20), .var 4, .var 5])]
    ([23, 22, 25, 24].map .var)).flat

def progs : List (Nat × Slp) := [(0, ⟨2, [.mul (.var 0) (.var 1)], [2]⟩), (4, window)]

def half : Code := { steps := lines.dropLast, res := (lines.getLastD default).args, progs := progs, extra := [] }

def ids : Ids := ⟨1, 2, 3, 4, 5⟩

variable (tab : ℤ → P521.F × P521.F)

/-- The coordinates of the multiples of `G` for all places; `tab m` stands for `m G`. -/
def rows (c d : Nat) : List P521.F :=
  places.flatMap fun i => let e := tab (digit c (5 * i) + 2 ^ 265 * digit d (5 * i)); [e.1, e.2]

def stage (id : Nat) (a : List P521.F) : List P521.F :=
  match progs.lookup id with
  | some p => p.eval a
  | none =>
    if id = 3 then let h := rows tab (a.getD 0 0).val (a.getD 1 0).val; h.drop 6 ++ h.take 6
    else (picks 60 0).result (a.headD 0).val a

def width (id : Nat) : Nat :=
  match progs.lookup id with
  | some p => p.outs.length
  | none => 112

/-- `X, Y, Z` from the numbers whose bits are the signs, and the coordinates. -/
def coreHalf (a : List P521.F) : List P521.F := evalNet (stage tab) half.steps half.res a

theorem rows_length (c d : Nat) : (rows tab c d).length = 112 := length_flat _ (fun _ => rfl) _

theorem stage_width (id : Nat) (a : List P521.F) : (stage tab id a).length = width id := by
  unfold stage width
  split
  · simp [Slp.eval]
  · split
    · simp [rows_length]
    · simp [Gather.result, picks, laneOuts]

theorem stages (ht : ∀ u w : Nat, IsAff ((2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31) : ℤ) • P521.G)
    (tab (2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31))).1
    (tab (2 * (u % 32 : ℕ) - 31 + 2 ^ 265 * (2 * (w % 32 : ℕ) - 31))).2) :
    HalfStages ids half fun id a b => stage tab id a = b where
  progs := List.forall_iff_forall_mem.1 ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  pickA _ _ _ h := h.symm
  pickB _ _ _ h := h.symm
  look c d _ h := ⟨_, rows_length tab c.val d.val, h.symm, fun j i hi => by
    obtain ⟨e1, e2⟩ := getD_flat (fun i => let e := tab (digit c.val (5 * i) + 2 ^ 265 * digit d.val (5 * i)); [e.1, e.2])
      (fun _ => rfl) 0 _ j i hi
    rw [rows, e1, e2]
    exact ht _ _⟩

end NistP.Models.Vartime.P521Avx512f.Model
