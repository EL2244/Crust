import Lang.CTime
import Lang.Demo
/-! Controls: the semantics of C is not empty, and it refuses what C leaves undefined. -/
namespace MlDsa.Lang.C
open E
def s0 : St := ⟨#[65535, 4294967295, junk], #[#[1, 2]]⟩
def x16 : E := var "x" .u16 0
example : (bin .mul x16 x16).eval s0 = none := by decide +kernel
example : (bin .mul (cast .u32 x16) x16).eval s0 = some 4294836225 := by decide +kernel
example : (bin .shl (lit 1) (lit 31)).eval s0 = none := by decide +kernel
example : (bin .shr (var "y" .u32 1) (lit 32)).eval s0 = none := by decide +kernel
example : (bin .lt (bin .sub (lit 0) (lit 1)) (var "y" .u32 1)).eval s0 = some 0 := by decide +kernel
example : (bin .shr (bin .sub (lit 0) (lit 1)) (lit 1)).eval s0 = none := by decide +kernel
example : (var "z" .u64 2).eval s0 = none := by decide +kernel
example : (get "a" .u8 0 (lit 2)).eval s0 = none := by decide +kernel
example : (bin .land (lit 0) (bin .div (lit 1) (lit 0))).eval s0 = some 0 := by decide +kernel
example : (ctLt64.app [lit 3, lit (2 ^ 63)]).eval s0 = some 1 := by decide +kernel
def size : Ev → Nat | .fault => 0 | .reveal _ => 1 | .reply .. => 2 | _ => 3
def ins : List Bytes := [[1], [], .replicate 32 7, .replicate 128 9]
example : (events (fun _ _ => 1) Demo.tiny ins).map size = [1, 1, 2] := by decide +kernel
/-- A variable that is read after its block, and two overlapping arguments of reveal. -/
example : ((S.seq (.ite (lit 1) (.set ⟨"x", .u8, 0, true⟩ none (lit 1)) .skip) (.reveal ⟨"y", .u8, 1, true⟩ (var "x" .u8 0))).timed 2 []
    (fun _ _ => 0) []).map size = [3, 3, 3, 0] := by decide +kernel
example : ((S.reveals ⟨"a", 0, lit 0, lit 2, true⟩ ⟨"a", 0, lit 1, lit 2, true⟩).timed 0 [] (fun _ _ => 0) [[1, 2, 3]]).map size = [3, 3, 3, 3, 0] := by
  decide +kernel
/-- A loop up to the last value of the counter ends, and one whose counter would wrap faults. -/
example : ((S.for "i" 0 (lit (2 ^ 64 - 3)) (lit (2 ^ 64 - 1)) none (.reveal ⟨"y", .u64, 1, true⟩ (var "i" .u64 0))).timed 2 []
    (fun _ _ => 0) []).filterMap (fun | .leak _ => none | .reveal v => some v | _ => some []) = [[2 ^ 64 - 3], [2 ^ 64 - 2]] := by decide +kernel
example : (((S.for "i" 0 (lit (2 ^ 64 - 1)) (bin .shl (cast .u128 (lit 1)) (lit 64)) none .skip).timed 1 []
    (fun _ _ => 0) []).map size).getLast? = some 0 := by decide +kernel
open Notation in
proc choose (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local t : sec u8[2];
  let b : u8 := priv[0] < 5;
  t[inp[0]] := sel(b, priv[1], 7);
  reply(inp[0 :+ 0]);
}
def words (l : Events) : List (List Nat) := l.map fun | .leak w => w | _ => [0]
def call (k x : Nat) : List Bytes := [[k], [], [x, 2 * x], []]
/-- The premises of entry_time are met, secrets do not show, public values do, and a plain comparison of a secret does. -/
example : (Program.check [choose]).isOk = true ∧ choose.entryChecked = true := by decide +kernel
example : (trace (fun _ _ => 0) choose (call 1 3)).all (size · != 0) = true := by decide +kernel
example : words (timed (fun _ _ => 0) choose (call 1 3)) = words (timed (fun _ _ => 0) choose (call 1 9)) := by decide +kernel
example : words (timed (fun _ _ => 0) choose (call 1 3)) ≠ words (timed (fun _ _ => 0) choose (call 0 3)) := by decide +kernel
example : let c := S.set ⟨"b", .u8, 0, true⟩ none (bin .lt (get "priv" .u8 2 (lit 0)) (lit 5))
    words (c.timed 1 [] (fun _ _ => 0) (call 1 3)) ≠ words (c.timed 1 [] (fun _ _ => 0) (call 1 9)) := by decide +kernel
/-- Each condition of a statement, met and just missed, on an array of three bytes. -/
def refused (c : S) : Bool := ((c.timed 2 [] (fun _ _ => 0) [[1, 2, 3]]).map size).contains 0
def minus (n : Nat) : E := bin .sub (lit 0) (lit n)
def piece (o n : E) : Span := ⟨"a", 0, o, n, true⟩
def x8 : E := var "x" .u8 0
def setX : S := .set ⟨"x", .u8, 0, true⟩ none (lit 1)
def readX : S := .set ⟨"y", .u8, 1, true⟩ none x8
def callee (only : List Bool) (a : List Span) (body : S := .skip) : S := .call ⟨"f", false, [], only, 0, []⟩ body none none [] a
example : ([minus 1, lit 0, lit 2, lit 3].map fun i => refused (.put "a" .u8 0 i none (lit 7))) = [true, false, false, true] := by decide +kernel
example : ([piece (minus 1) (lit 1), piece (lit 1) (minus 1), piece (lit 0) (lit 3), piece (lit 3) (lit 0), piece (lit 1) (lit 3), piece (lit 4) (lit 0)].map
    fun y => refused (.reply y (piece (lit 0) (lit 0)))) = [true, true, false, false, true, true] := by decide +kernel
example : ([.seq setX readX, readX, .seq (.ite (lit 1) setX .skip) readX, .seq (.ite (lit 0) .skip setX) readX,
    .seq (.for "i" 1 (lit 0) (lit 1) none setX) readX, .for "i" 0 (lit 0) (lit 2) none (.set ⟨"i", .u64, 0, false⟩ none (lit 5)),
    .seq (.for "i" 0 (lit 0) (lit 1) none .skip) readX].map refused) = [false, true, true, true, true, true, true] := by decide +kernel
example : let (p, q, r) := (piece (lit 0) (lit 2), piece (lit 1) (lit 2), piece (lit 2) (lit 1))
    ([callee [false, false] [p, q], callee [true, false] [p, q], callee [false, true] [p, q], callee [true, true] [p, r], callee [true] [p, q],
      callee [false, false] [p], callee [] [] .ret, .ret].map refused) = [false, true, true, false, true, true, true, false] := by decide +kernel
example : [load .int 0, load .u8 255, load .u8 256, (lit (2 ^ 64 - 1)).eval s0, (lit (2 ^ 64)).eval s0] =
    [none, some 255, none, some (2 ^ 64 - 1), none] := by decide +kernel
example : B.shows .u64 .u32 (some (2 ^ 33 - 1)) (some (2 ^ 32 - 1)) .mul = [some 1, some 0] ∧ B.shows .u32 .int (some 3) (some 4) .mul = [] := by decide +kernel
/-- Different values show different words, and two regions are apart exactly if they share no place. -/
example : ([none, some (-2), some (-1), some 0, some 1, some 2].map fun v =>
    words ((tell (m := StateM Events) (fun e => modify (e :: ·)) [v]).run.run []).2).Nodup := by decide +kernel
example : ∀ a < 2, ∀ o < 4, ∀ n < 4, ∀ p < 4, ∀ k < 4,
    apart ⟨0, o, n⟩ ⟨a, p, k⟩ = (a != 0 || (List.range 8).all fun i => !(o ≤ i && i < o + n && p ≤ i && i < p + k)) := by decide +kernel
end MlDsa.Lang.C
