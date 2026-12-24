import NistP.Small.Clang.ReadFaults
import NistP.Small.Init.Neon384AnyLaws
import NistP.Small.Init.Ifma384AnyLaws
import NistP.Small.Clang.Mulx384Any
import NistP.Small.Init.Neon384Laws
import NistP.Small.Init.Ifma384Laws
/-! # Controls: faults that show only at values of cpu or of a stamp that no list has -/
namespace NistP.Small.Init.AnyFaults
open NistP.Edge NistP.Small.Text NistP.Small.Clang

def edit (s a b : String) : String := if (s.splitOn a).length > 1 then s.replace a b else ""
def made (P : Program) (D : Dump) (n : ℕ) : Bool := Sym.checkJobs (base P) [some paceFn] [] (paceJobs 0) &&
  Plot.initPaths.any (·.all fun π => (runWay P rules ((paceJobs 0).map (·.sum) ++ Prep.outsides (both D) 500 0) (entry D n) π).isSome)
def arm (a b : String) := let l := edit a64 a b
  (made (Neon384.Any.maker 1 67844 4 l) (Text.Neon384.dump 4) (Text.Neon384.head 4).length, Neon384.check 4 (Neon384.maker 4 1 l) [] (Text.Neon384.head 4) (Neon384.known 4))
def wide (a b : String) := let l := edit x86 a b
  (made (Ifma384.Any.maker 1 81921 1 l) (Text.Ifma384.dump 3) (Text.Ifma384.head 3).length, Ifma384.check 3 (Ifma384.maker 3 1 l) [] (Text.Ifma384.head 3) (Ifma384.known 3))

/-- a further bit of cpu in MODE or in PACE is refused, though a listed case takes it. -/
#control init_bits : [arm "and i32 %cpu, 280" "and i32 %cpu, 280", arm "and i32 %cpu, 280" "and i32 %cpu, 1048856", wide "%conv4 = zext i32 %cpu to i64" "%f1 = lshr i32 %cpu, 11\n  %f2 = or i32 %cpu, %f1\n  %conv4 = zext i32 %f2 to i64"] = [(true, true), (false, true), (false, true)]

def prepared (i : ℕ) (b : String) := let l := edit x86 "%and6 = and i32 %cpu, 1\n" b
  (Prep.Mulx384.check 2 (Mulx384.anyWriter 3 i 65571 2 false l) [] i, Prep.Mulx384.check 2 (Mulx384.writer 2 3 i none (Text.Mulx384.head 2) l) [] i)
/-- so is a choice of the field by a further bit. -/
#control writer_bits : [prepared 0 "%and6 = and i32 %cpu, 1\n", prepared 0 "%and6 = and i32 %cpu, 1048577\n", prepared 3 "%and6 = and i32 %cpu, 1048577\n"] = [(true, true), (false, true), (false, true)]

def refused (c : ℕ × ℕ × ℕ × ℕ × Bool) (a b : String) : Bool :=
  runWays (Mulx384.anyRefuser c (edit x86 a b)) rules [] refuseSum [[[true]]] (fun _ => ()) (differs 1 ((Text.Mulx384.head 2).getD stampAt 0) [.c 0, .c 1])
def without (r p x y : String) := (s!"  {r} = icmp {p} i64 {x}, {y}", s!"  %xa = or i64 {x}, 2\n  %ya = or i64 {y}, 2\n  {r} = icmp {p} i64 %xa, %ya")
/-- and a comparison of stamps that leaves out one bit. -/
#control stamp_bit : [((0, 3, 65571, 2, false), without "%cmp3" "eq" "%3" "%call2"), ((0, 4, 73763, 2, true), without "%cmp17" "ne" "%5" "%6"), ((0, 5, 65571, 2, true), without "%cmp" "ne" "%0" "%1")].all fun (c, e) =>
  refused c e.1 e.1 && stillRead x86 (edit x86 e.1 e.2) && !refused c e.1 e.2

end NistP.Small.Init.AnyFaults
