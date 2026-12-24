import Lang.CToStmt
import Lang.KeccakProg
/-! Small programs whose time depends on their input, or which go wrong on it. -/
namespace MlDsa.Timing
open Lang

def id64 : Proc := ⟨⟨"f", 1, [⟨"a", .u64, .pub⟩], [], []⟩, .skip, .bin .shr .u64 (.lit 1) (.var 0)⟩
def fill : Proc := ⟨⟨"g", 0, [], [⟨"a", .u8, .pub, some 1, true⟩], []⟩, .put 0 (.lit 0) (.lit 0), .lit 0⟩
/-- On the variable x: a branch, the bounds of a loop, the index of a load, a store and a table, the amount of a shift and a rotation, both
operands of division, remainder and long product, a division z within other expressions, a comparison in a condition, argument and result
of a call, and a part of an array. -/
def ways : List Stmt :=
  let (x, big) := (Expr.var 0, Expr.bin .shl .u64 (.var 0) (.lit 32))
  let (y, z) := (Stmt.set 1, Expr.bin .div .u64 (.lit 0) (.bin .add .u64 x (.lit 1)))
  [.ite x .skip .skip, .for 2 (.lit 0) x .skip, .for 2 x (.lit 0) .skip, y (.get 4 x), .put 4 x (.lit 0),
    y (.tab Kp.keccak_rc x), y (.bin .shl .u64 (.lit 1) x), y (.bin .shr .u64 (.lit 1) x), y (.bin .rotl .u64 (.lit 1) x),
    y (.bin .div .u64 x (.lit 3)), y z, y (.bin .mod .u64 x (.lit 3)),
    y (.bin .mul .u64 big (.lit 3)), y (.bin .mul .u64 (.lit 3) big), y (.bin .wmul .u64 big (.lit 3)), y (.bin .mulhi .u64 big (.lit 3)),
    y (.get 4 z), y (.bin .xor .u64 z (.lit (2 ^ 64 - 1))), y (.bin .wsub .u64 (.lit 0) z), y (.bin .mulhi .u64 z (.lit 3)),
    y (.sel z (.lit 0) (.lit 0)), y (.sel (.lit 0) z (.lit 0)), y (.sel (.lit 0) (.lit 0) z),
    .ite (.bin .lt .u64 x (.lit 2)) .skip .skip, .ite (.bin .le .u64 x (.lit 2)) .skip .skip, .ite (.bin .eq .u64 x (.lit 2)) .skip .skip,
    .ite (.bin .ne .u64 x (.lit 2)) .skip .skip, .seq (y x) (y (.bin .div .u64 (.var 1) (.lit 3))),
    .call fill.head fill.body fill.res none [] [⟨4, x, .lit 1⟩], .call id64.head id64.body id64.res (some 1) [x] [],
    .call id64.head id64.body id64.res (some 1) [.bin .and .u64 (.lit 0) (.get 4 x)] [], .reveal 1 (.get 4 x),
    .reveals ⟨4, x, .lit 0⟩ ⟨0, .lit 0, .lit 0⟩, .reveals ⟨4, .lit 0, .lit 0⟩ ⟨0, x, .lit 0⟩, .reply ⟨4, x, .lit 0⟩ ⟨0, .lit 0, .lit 0⟩,
    .reply ⟨0, .lit 0, .lit 0⟩ ⟨4, .lit 0, x⟩]
/-- A choice on a public value, which C writes as a branch. -/
def choice : Stmt := .set 1 (.sel (.var 0) (.lit 0) (.lit 0))
/-- Harmless at x = 0. At x = 1, what C leaves undefined: shifts by the width, division by zero,
indices and parts beyond the end, a copy onto itself, and a variable without a value. -/
def wrongs : List Stmt :=
  let (y, x, two) := (Stmt.set 1, Expr.var 0, Expr.bin .add .u64 (.var 0) (.var 0))
  let (width, zero) := (Expr.bin .add .u64 x (.lit 63), Expr.bin .sub .u64 (.lit 1) x)
  [y (.bin .shl .u64 x width), y (.bin .shr .u64 x width), y (.bin .div .u64 x zero), y (.bin .mod .u64 x zero), y (.get 4 two),
    .put 4 two (.lit 0), y (.tab Kp.keccak_rc (.bin .add .u64 x (.lit 23))), .reply ⟨4, x, two⟩ ⟨0, .lit 0, .lit 0⟩,
    .reply ⟨4, .bin .add .u64 two x, .lit 0⟩ ⟨0, .lit 0, .lit 0⟩, .call fill.head fill.body fill.res none [] [⟨4, two, .lit 1⟩],
    .ite x (.reveals ⟨4, .lit 0, x⟩ ⟨4, .lit 0, x⟩) .skip, .ite x (.set 0 (.var 1)) .skip,
    .seq (.ite x (y x) .skip) (.ite x (.set 0 (.var 1)) .skip)]
/-- The same for a written argument that meets another, overflow after the promotion to int, and, outside the subset, a loop
whose body changes the counter. -/
def clashes : List Stmt :=
  [.call { fill.head with params := fill.head.params ++ fill.head.params } .skip (.lit 0) none [] [⟨4, .lit 1, .lit 1⟩, ⟨4, .var 0, .lit 1⟩],
    .set 1 (.bin .shl .u8 (.low .u8 (.var 0)) (.lit 31)), .set 1 (.bin .shl .u16 (.low .u16 (.var 0)) (.lit 31)),
    .for 2 (.lit 0) (.lit 1) (.set 2 (.var 0))]
/-- The entry that reads x from the first byte of inp and does c. -/
def leaky (c : Stmt) : Proc where
  head := ⟨"e", 0, [⟨"x", .u64, .pub⟩, ⟨"y", .u64, .pub⟩, ⟨"i", .u64, .pub⟩],
    [⟨"inp", .u8, .pub, none, false⟩, ⟨"msg", .u8, .pub, none, false⟩, ⟨"priv", .u8, .sec, none, false⟩, ⟨"coins", .u8, .sec, none, false⟩],
    [⟨"t", .u8, .pub, some 2, false⟩]⟩
  body := .seq (.set 0 (.get 0 (.lit 0))) c
  res := .lit 0

end MlDsa.Timing
