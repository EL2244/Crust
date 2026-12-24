import Oracle
import Hiding.Code.FastForms
import Hiding.Code.BodyChecks
import Std.Data.HashSet
/-! decode TABLE DIR: the decoding part of the finder for one wallet proof (Row, Rows and Spelled 0 of Statement.lean, with no wrong column left after keep).
It tests the columns of one coset of 8,192 places, fills the places that no rerun opened, reads the bit rows, and looks among them for the calls of the notes. -/
open ByteValidator hiding IO
open Native Mk
/-- The inverse of a square matrix, by elimination. -/
def invert (A : Array V) : Array V := Id.run do
  let n := A.size; let mut M := A.mapIdx fun i r => r ++ tab n fun j => if i = j then 1 else 0
  for c in [0:n] do
    let p := ((List.range' c (n - c)).find? (M[·]![c]! != 0)).getD c; M := M.swapIfInBounds c p
    let k := (M[c]![c]!)⁻¹; let r := M[c]!.map (k * ·); M := M.mapIdx fun i x => if i = c then r else let y := x[c]!; if y = 0 then x else x.zipWith (· + y * ·) r
  return M.map (·.extract n (2 * n))
partial def readCols (b : ByteArray) (o : Nat) (a : Array (Option Str)) : Array (Option Str) :=
  if b.size ≤ o then a else let n := natAt b (o + 2) 2; readCols b (o + 4 + n) (a.set! (natAt b o 2) (some (slice b (o + 4) n)))
def key (a : St) : List UInt64 := a.toList
def main (a : List String) : IO Unit := do
  let rd := fun (n : String) => IO.FS.readBinFile (System.FilePath.mk (a.getD 1 "") / n); let T := CodeLoaders.tables (← IO.FS.readBinFile (a.headD "")); let g ← getOracle
  let it ← rd "item"; let s := fun o n => slice it (1 + o) n; let pid := s 48 31; let nx := s 304 32; let e := natAt it 9 4
  let some r := rnds g (s 272 96) (s 784 420) 0 [] 7 | throw (.userError "no Derive")
  let some co := T.coins 0 (r.1.map (·.ans)) | throw (.userError "no coins")
  let S := segs 624 (GP.wid T) (unpack (← rd "body")); let U := readCols (← rd "columns") 0 (.replicate 65536 none)
  let gaps := fun c => ((List.range 8192).filter fun p => U[8192 * c + p]!.isNone).length
  let c := (List.range 8).foldl (fun b c => if gaps c < gaps b then c else b) 0; let o := 8192 * c
  let kept := ptab 8192 fun p => U[o + p]!.filter fun u => T.keep (co.take T.n6) (nx ++ S[3]!) (nx ++ S[10]!) (o + p) u
  let miss := ((List.range 8192).filter (kept[·]!.isNone)).toArray; let m := miss.size
  IO.println s!"coset {c}: opened {8192 - gaps c}, of which the test refuses {m - gaps c}"
  let some' := ((List.range 8192).filterMap fun p => kept[p]!.map (p, ·)).take 64
  let wrong := some'.countP fun (p, u) => T.keep (co.take T.n6) (nx ++ S[3]!) (nx ++ S[10]!) (o + p) (u.modify (32 + p * 37 % (2 * T.ns)) (· ^^^ 1))
  IO.println s!"control: of {some'.length} columns with one bit altered, the test passes {wrong}"
  let inv := fun (v : V) => ifft (Array.replicate o 0 ++ v) 13 o
  let E := ptab m fun i => inv (tab 8192 fun p => if p = miss[i]! then 1 else 0)
  let M := invert (tab m fun i => tab m fun j => E[j]![8192 - m + i]!)
  let cols := kept.map fun u => symsGo T.ns ((u.getD []).drop 32) #[]
  let rows := ptab T.ns fun j => let w := inv (tab 8192 fun p => if kept[p]!.isSome then cols[p]![j]! else 0)
    let x := M.map fun r => dotAt r 0 w (8192 - m) m
    tab 8192 fun I => (phiInv (w[I]! + sum m fun i => x[i]! * E[i]![I]!)).toNat
  IO.println s!"rows {T.ns}, of degree below 6,496 and with symbols of 16 bits: {rows.countP fun φ => (List.range 8192).all fun I => φ[I]! < (if I < 6496 then 65536 else 1)}"
  let known : Std.HashSet (List UInt64) := rows.foldl (fun K φ => (List.range 64).foldl (fun K q => K.insert ((List.range 25).map fun l => (List.range 64).foldr (fun z y =>
    let n := 64 * l + z; y <<< 1 ||| (φ[4 * (if n < 1560 then n + 64 else n - 1539) + q / 16]!.testBit (q % 16)).toUInt64) 0)) K) ∅
  let spelled := fun (x : Str) => (sponge x).1.all fun y => known.contains (key (mid y 0))
  let cf : Cfg := ⟨pid, 1, 0, 0, 0, ⟨0, [], 0, 0⟩, []⟩; let nb ← rd "notes"
  IO.println s!"distinct bit rows {known.size}"
  for i in [0:nb.size / 176] do
    let t := fun o n => slice nb (176 * i + o) n; let y : Note := ⟨t 0 64, t 64 32, t 96 32, t 128 32, val (t 160 8), val (t 168 8)⟩
    let l := [y.nkc cf, y.pkc cf, y.owc cf, y.call cf] ++ (List.range (e + 1)).flatMap fun f => [y.yc cf f, two 12 0 (H (y.yc cf f)) []]
    IO.println s!"input {i}: {l.countP spelled} of {l.length} strings of the note are spelled; with the value raised by 1: {spelled ({y with v := y.v + 1}.call cf)}"
