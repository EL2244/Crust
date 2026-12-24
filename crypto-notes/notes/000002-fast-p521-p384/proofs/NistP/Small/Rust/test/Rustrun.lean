import NistP.Small.Check.Flat
import NistP.Edge.System
/-! rustrun LOWERED SIZE JUNK CODE VECTORS: the portable machine of the crate in the interpreter, on lines of testdata.  For tests.
After Curve::new each line runs in a thread, on a copy of the memory; the first point that is accepted is also prepared, as a key and as a peer.  Barriers and the clearing of registers are left out, and memcmp is put in. -/
open NistP.Edge NistP.Small NistP.Small.Rust

def memcmp := "define i32 @memcmp(ptr %a, ptr %b, i64 %n) {\nstart:\n  br label %l\nl:\n  %i = phi i64 [ 0, %start ], [ %j, %m ]\n  %e = icmp eq i64 %i, %n\n  br i1 %e, label %y, label %t\nt:\n  %p = getelementptr i8, ptr %a, i64 %i\n  %q = getelementptr i8, ptr %b, i64 %i\n  %u = load i8, ptr %p, align 1\n  %v = load i8, ptr %q, align 1\n  %c = icmp eq i8 %u, %v\n  br i1 %c, label %m, label %d\nm:\n  %j = add i64 %i, 1\n  br label %l\ny:\n  ret i32 0\nd:\n  %g = icmp ult i8 %u, %v\n  %r = select i1 %g, i32 -1, i32 1\n  ret i32 %r\n}\n"
def unhex (s : String) : List Nat :=
  let d := s.toList.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  if s.all (fun c => c.isDigit || 'a' ≤ c && c ≤ 'f') then (List.range (d.length / 2)).map fun i => 16 * d[2 * i]! + d[2 * i + 1]! else []

unsafe def main (a : List String) : IO UInt32 := do
  let [ll, size, junk, code, vectors] := a | throw (.userError "arguments")
  let L := size.toNat!
  let text := "\n".intercalate (((← IO.FS.readFile ll).splitOn "\n").filter fun l => (l.splitOn "\"dsb nsh").length == 1) ++ memcmp
  let heads ← ["machine.h", "fastp.h", "words.h", "comb.h"].mapM fun h => do pure (h, ← IO.FS.readFile s!"{code}/{h}")
  let P := program text "" "" "" (heads ++ C.system) (fun _ => "") junk.toNat!
  let P ← Runtime.markPersistent { P with funcs := P.funcs.map fun f => if f.1 == q "arch::clear_registers" then (f.1, { f.2 with body := .unset }) else f }      -- shared by the threads
  let g := P.data.length
  let words := 32 + Llvm.room + 100000
  let w : Array Cell := ([(Llvm.read text 0 fun _ _ => none).2.1, 8 * (32 + Llvm.room), 0].flatMap fun x => (encode 8 (.int x)).getD []).toArray ++ .replicate (8 * (words - 3)) .unset
  let first ← IO.mkRef ((P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : NistP.Edge.Block)).toArray ++ #[⟨w, true, 8, none⟩, ⟨.replicate 65536 .unset, true, 1, none⟩])
  let go (mem : IO.Ref Mem) (f : String) (args : List Nat) : IO Val := do
    let m ← mem.swap #[]
    let some (.ok v, s) := run P (fun _ _ _ => none) 100000000 f (.ptr ⟨g, 0, 8 * words, 0⟩ :: .ptr ⟨g + 1, 0, 65536, 0⟩ :: args.map .int) ⟨#[], m, []⟩ | throw (.userError s!"stuck in {f} {args}")
    mem.set s.mem; pure v
  let born (n kind : Nat) : IO Nat := do pure ((← go first "fastp_born" [n, kind]).nat.getD 0)
  let put (mem : IO.Ref Mem) (p : Nat) (l : List Nat) : IO Unit := for (x, i) in l.zipIdx do discard (go mem ".put" [p + i, x, 1])
  let get (mem : IO.Ref Mem) (p n : Nat) : IO (List Nat) := do
    let .ptr x ← go mem "fastp_at" [p] | throw (.userError "place")
    pure ((Mem.read (← mem.get) x n).map fun | .byte b => b.toNat | _ => 999)
  let store ← born (8 * (curveRoom + 3)) 0; let tables ← born (8 * 28672) 0; let given ← born 72 0
  let l ← [(8 * ownWords, 0), (8 * workSize, 0), (L, 1), (L, 1), (128, 1), (2 * L, 1), (2 * L, 1), (2 * L, 1)].mapM fun x => born x.1 x.2
  let [_, _, d, k, digest, point, signature, out] := l | throw (.userError "objects")
  let call (mem : IO.Ref Mem) (words a n room start : Nat) : IO Nat := do
    for (x, i) in (l ++ [words]).zipIdx do discard (go mem ".put" [given + 8 * i, x, 8])
    pure ((← go mem "fastp_rust" [L / 66, given, a, n, room, start, 1]).nat.getD 9)
  unless (← call first (store + 24) 8 0 curveRoom 0) == 0 do throw (.userError "new")
  let made ← Runtime.markPersistent (← first.get)
  let one (x : Array String) (prepared : Bool) : IO Bool := do
    let mem ← IO.mkRef made
    let (put, get, call) := (put mem, get mem, call mem)
    let (u, v, y) := (unhex x[2]!, unhex x[3]!, unhex (x.getD 4 ""))
    match x[0]! with
    | "base" => put d u; pure ((← call 0 0 0 0 0) == 0 && (← get out (2 * L)) == v)
    | "sign" => put d u; put k v; put digest y; let s ← call 0 2 y.length 0 0; let o ← get out (2 * L); pure (if (unhex x[5]!).isEmpty then s == 1 else s == 0 && o == unhex x[5]!)
    | "mul" =>
      put d u; put point v
      let s ← if prepared then pure ((← call (tables + 40) 7 0 peerRoom 3) + (← call (tables + 40) 5 0 peerRoom 3)) else call 0 1 0 0 0
      pure ((s, ← get out L) == if y.length ≥ L then (0, y.take L) else (1, .replicate L 0))
    | _ =>
      put point u; put digest v; put signature y
      let s ← if prepared then pure ((← call (tables + 40) 6 0 keyRoom 3) + (← call (tables + 40) 4 v.length keyRoom 3)) else call 0 3 v.length 0 0
      pure (s == if x[5]! == "ok" then 0 else 1)
  let lines := (← IO.FS.lines vectors).map fun l => (l.splitOn " ").toArray
  let prepared := #[lines.find? fun x => x[0]! == "verify" && x[5]! == "ok", lines.find? fun x => x[0]! == "mul" && x[4]!.length ≥ 2 * L].filterMap id
  let jobs := prepared.map (·, true) ++ lines.map (·, false)
  let runs ← jobs.mapM fun (x, p) => IO.asTask (prio := .dedicated) do let ok ← one x p; IO.eprintln s!"{x[0]!} {x[2]!.take 20} {p} {ok}"; pure ok
  let bad := ((← runs.mapM fun t => IO.ofExcept t.get).filter (!·)).size
  IO.println s!"{(System.FilePath.mk ll).fileName.getD ""} {size} junk {junk}: {lines.size} lines, {prepared.size} of them also prepared, {bad} differ"
  pure bad.toUInt32
