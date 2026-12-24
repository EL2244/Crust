import Fast
import Fips.KeccakFast
import Ready
/-! Whole calls on the model, from the first states that call.c reads off the processor. No theorem uses it.
Arguments: ARCH IMAGE SPEC MODE. real: the image runs its own code for the hash functions; step: the same, with the line steps; ideal: they are oracles; probe: after one first
state come lines with a name and bytes, which are run in the place of the entry, with oracles; short: as real. In the last two modes each step goes by the text of Call.move.
Lines: out (address, flags and registers at a call out), mem (a sum over the memory outside the stack, at the end also over the stack), reveal, reply, leave (address and
registers after the return), last (flags, registers, a sum over stack and written ranges), steps (count, depth of the stack, a sum over
addresses and registers), fault. Ready is the text of Call.Ready as a list of tests, written by native.py. -/
open MlDsa MlDsa.Processor Isa Isa.Core

def digit (c : UInt8) : Nat := if c ≥ 97 then c.toNat - 87 else c.toNat - 48
def unhex (s : String) : Nat := s.toUTF8.foldl (fun n c => 16 * n + digit c) 0
def octets (s : String) : Array Nat := let b := s.toUTF8; (Array.range (b.size / 2)).map fun k => 16 * digit b[2 * k + 1]! + digit b[2 * k + 2]!
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def spell (l : Bytes) : String := " ." ++ String.join (l.map fun b => (hex (256 + b)).drop 1 |>.toString)
def words (l : List Nat) : String := String.join (l.map (" " ++ hex ·))
def sum (h : UInt64) (v : Nat) : UInt64 := let h := (h ^^^ v.toUInt64) * 0x100000001b3; h ^^^ h >>> 32
def over (h : UInt64) (m : ByteArray) (a b : Nat) : UInt64 := (b - a).fold (fun k _ h => sum h (m.get! (a + k)).toNat) h
/-- The location of general register k, among n. -/
def gen (n k : Nat) : Loc := if n = 16 then k else if k = 31 then A64.spLoc else A64.xLoc k
def flagAt (n : Nat) : List (Loc × Nat) := if n = 16 then [(.cf, 0), (.zf, 6), (.sf, 7), (.of, 11)] else [(.of, 0), (.cf, 1), (.zf, 2), (.sf, 3)]
/-- PF and AF after a comparison of words with the low bytes in v. -/
def parities (v : Nat) : Nat :=
  let (a, b) := (v % 256, v / 256 % 256)
  4 * (1 - ((List.range 8).map ((a + 256 - b) >>> · % 2)).sum % 2) + 16 * (a % 16 < b % 16 : Bool).toNat
/-- Flags and registers in the order of the processor, with ? for those that ρ lacks. -/
def flags (n : Nat) (ρ : Loc → Option Nat) : String := (((flagAt n).mapM fun (l, k) => (ρ l).map (· <<< k)).map fun l : List Nat => hex (l.sum + (ρ Machine.parity).elim 0 parities)).getD "?"
def regs (n : Nat) (ρ : Loc → Option Nat) : String := String.join (((List.range n).map fun k => " " ++ (ρ (gen n k)).elim "?" hex) ++
  (List.range n).map fun k => " " ++ (ρ (.v k 0)).elim "?" fun a => hex (a + 2 ^ 64 * (ρ (.v k 1)).getD 0))
/-- The locations from flags and registers; those that the processor does not tell hold 5. -/
def spread (n f : Nat) (l : List Nat) : Loc → W :=
  let a := (flagAt n).foldl (fun a (l, k) => a.set! l (.ofNat 64 (f >>> k % 2))) (Array.replicate Loc.count 5)
  let a := n.fold (fun k _ a => ((a.set! (gen n k) (.ofNat 64 l[k]!)).set! (Loc.v k 0) (.ofNat 64 l[n + k]!)).set! (Loc.v k 1) (.ofNat 64 (l[n + k]! >>> 64))) a
  (a.getD · 0)

partial def run (c : Call) (R : Rights) (code : Array (Option Fast.Known)) (n : Nat) (quiet follow : Bool) (x : Fast.Held) (steps low : Nat) (trace : UInt64) : IO Bool := do
  let say (t : String) : IO Unit := unless quiet do IO.println t
  let (ip, lo) := (x.rip.toNat, 0x10000)
  let rest (_ : Unit) := over (over 0 x.mem lo (c.top - c.I.stack)) x.mem c.top x.mem.size
  let shown (l : List Nat) := let ρ := (List.lookup · (c.T.seen.zip l)); flags n ρ ++ regs n ρ
  if ip = c.P.back then
    let [.leak l] := c.last x.state | say "fault"; return false
    say s!"last {shown l} {hex ((l.drop c.T.seen.length).foldl sum 1).toNat}\nmem {hex (rest ()).toNat} {hex (over 0 x.mem (c.top - c.I.stack) c.top).toNat}"
    if follow then say s!"steps {steps} {c.top - low} {hex trace.toNat}"
    return true
  let inner := ip ∉ c.P.shell.drop 1
  let trace := if inner ∧ follow then n.fold (fun k _ h => if k = 18 then h else sum h x.reg[gen n k]!.toNat) (sum trace ip) else trace
  let mem := if inner then 0 else rest ()
  let some (l, t) := Fast.move c R code KeccakFast.oracle x | say "fault"; return false
  if inner then run c R code n quiet follow t (steps + 1) (min low t.reg[c.T.sp]!.toNat) trace else
  for e in l do match e with
    | .leak (ip :: r) => say s!"out {hex ip} {shown r}\nmem {hex mem.toNat}"
    | .reveal w => say s!"reveal{words w}"
    | .reply a b => say s!"reply{spell a}{spell b}"
    | _ => say "?"
  say s!"leave {hex t.rip.toNat}{regs n fun l => t.reg[l]?.map (·.toNat)}"
  run c R code n quiet follow t steps low trace

def main (a : List String) : IO Unit := do
  let (T, n) := if a[0]! = "a64" then (Machine.a64, 32) else (Machine.x64, 16)
  let image := (← IO.FS.readBinFile a[1]!).data.map (·.toNat)
  let spec := (← IO.FS.lines a[2]!).toList.map (·.splitOn " ")
  let hooks := (spec.filter (·.head! == "hook")).map fun h => (h[1]!.toNat!, if h[2]! = "shake128" then Dom.shake128 else .shake256, h[3]!.toNat!)
  let inp ← IO.getStdin
  repeat
    let line ← inp.getLine
    if line.isEmpty then break
    let [h, arr, io, r, j, m] := (line.trimAscii.toString.splitOn " |").map (·.splitOn " " |>.drop 1) | continue
    let e := (spec.find? (·.take 2 == ["entry", h[0]!])).getD []
    let head : Lang.Head := ⟨h[0]!, 0, [], (e.drop 4).map fun p => ⟨"", .u8, .pub, p.toNat?, false⟩, []⟩
    let (r, j) := (spread n (unhex h[5]!) (r.map unhex), spread n 0 (j.map unhex))
    let arr := (List.range (arr.length / 2)).map fun k => (unhex arr[2 * k]!, unhex arr[2 * k + 1]!)
    let mem := Array.replicate 0x10000 0 ++ octets m[0]!
    let dirt (i : W) : Byte := .ofNat 8 (i.toNat * 7 + i.toNat / 251)
    let P : Processor.Place := ⟨unhex h[1]!, unhex h[2]!, unhex h[3]!, arr.map (·.1), (io.take 3).map unhex, unhex h[4]!, r⟩
    let one (quiet : Bool) (patch : Array Nat) : IO Bool := do
      let k := e[2]!.toNat!
      let c : Call := ⟨T, ⟨(Lang.splice image k patch).toList, spec[0]![1]!.toNat!, hooks⟩, P, k, e[3]!.toNat!, head, arr.map (·.2),
        id, quiet ∨ a[3]! = "ideal"⟩
      -- The callbacks of call.c write nothing between the ranges.
      let R := c.rights
      let junk (s : State) : State := { s with
        reg := fun l => if T.link = some l ∧ !quiet then s.reg l else j l
        mem := fun a => if s.rip.toNat ∈ P.shell.drop 1 ∧ !inside (R.stack :: R.read ++ R.write) a.toNat 1 then s.mem a else dirt a }
      let c := { c with junk }
      let x : Fast.Held := ⟨.ofFn (n := Loc.count) (r ·), ⟨(Lang.splice mem (P.code + k) patch).map (·.toUInt8)⟩, .ofNat 64 (P.code + k)⟩
      for (name, ok) in c.ready x.state (arr.map fun (p, l) => (mem.extract p (p + l)).toList) do unless ok do IO.println s!"not ready: {name}"
      run c R (if quiet ∨ a[3]! = "short" then #[] else Fast.table c x.state) n quiet (a[3]! = "step") x 0 c.top 0
    if a[3]! ≠ "probe" then IO.println s!"start {h[0]!}"; discard (one false #[]) else
    repeat
      let [name, b] := (← inp.getLine).trimAscii.toString.splitOn " " | break
      IO.println s!"{name} {if ← one true (octets b) then "ends" else "fault"}"
