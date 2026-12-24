import NistP.Small.Check.LlvmRun
import NistP.Small.Check.Walk
/-! ubrun CORPUS i n: the parser on the cases of CORPUS/cases.tsv (file, r or c, words, function, numbers, expected, source, class), those of file number i modulo n.  It prints for each case its line,
a verdict, the values with junk 0, with 0xa5, with aliases read and with flags as tests, and whether junk stays unseen.
ubrun CORPUS LINE JUNK ALIASES LOUD: one case of CORPUS/long.tsv by the machine of Check/Step, which accepts a call only if it ends with the value named.  For tests. -/
open NistP.Edge NistP.Small NistP.Small.Llvm NistP.Small.Step

def views (c f : String) : Option (List Code → Code) :=
  if f == "@llvm.expect.i1" then some (·.headD .stop)
  else if f == "@t_born" then some fun l => flat "fastp_born" (l ++ [k 0])
  else if ["\"\"\"=r,0\"", "\"\"\"=r,0,~{dirflag},~{fpsr},~{flags}\""].contains f && c.startsWith "@opaque" then some fun l => .store 8 (cell (k 3)) (join l) else none

/-- The call by Check/Step: it ends with the value want; or, without want, it shows nothing of word 15 of W, which is secret. -/
def walked (R : Program × Nat × Names Nat) (f : String) (args : List Nat) (words : Nat) (want : Option Nat) : IO (Bool × Nat) := do
  let v (i : Nat) := Code.get (2 + i)
  let inner := seqs [.store 8 W (k R.2.1), .store 8 (cell (k 1)) (k (8 * (32 + Llvm.room))), .store 8 (cell (k 2)) (k 0), .store 8 (cell (k 15)) (.load 8 (.get 2)), .set 3 (flat f (args.map k)), b64 .div (.get 3) (k 3), .ret (.get 3)]
  let P : Program := ⟨("go", ⟨2, 4, .scope 2 (k (8 * (32 + Llvm.room + words))) 8 (.scope 3 (k (8 * min words 32768)) 1 (.ret (calls "in" [v 0, v 1, .get 0])))⟩) :: ("in", ⟨3, 4, inner⟩) :: R.1.funcs, R.1.data⟩
  let job := want.elim (alike P "none" false "go" 8 8 8 []) fun w => going P "go" 8 8 (.none, [], w)
  let (m, nD) := (if modulus P == 1 then 2 ^ 31 - 1 else modulus P, P.data.length)
  let t := table m (marked P) P.funcs
  let some first := job.first nD m t (constants P) | return (false, 0)
  let E := job.aim.env nD m t
  let mut (g, n) := (first, 0)
  repeat
    if isDone (some g) then return (true, n)
    let some x := step E g | break
    (g, n) := (x, n + 1)
  if (← IO.getEnv "WHERE").isSome then if let .run c _ K s _ := g then
    IO.eprintln s!"{(P.funcs.filter (·.2.vars == s.nv)).map (·.1)} {(toString (repr c)).take 900} {(K.take 6).map fun | .seq b => ((toString (repr b)).take 500).toString | _ => "-"}"
  return (false, n)

/-- expected: a number; ub, poison or trap; open:v if the value depends on undef or addresses (v with undef as zero). -/
def verdict (want : String) (a b c d : Option Nat) (unseen : Bool) : String :=
  if want.isNat then (if [a, b, c, d].any (·.any (· != want.toNat!)) then "FAULT-value" else if a.isNone || b.isNone || d.isNone then "stuck" else if c.isNone then "stuck-aliases" else if unseen then "equal" else "stuck-junk")
  else if [a, b, c, d].all (·.isNone) then "refused" else if c.isNone then "refused-aliases" else if !unseen then "refused-junk" else if want.startsWith "open:" then "open" else "FAULT-" ++ want

def loud (t : String) := t ++ "!loud = !{}\n"
def main (a : List String) : IO Unit := do
  if let [d, j, junk, aliases, l] := a then
    let [f, mode, words, fn, args, want, _, _] := ((← IO.FS.lines s!"{d}/long.tsv")[j.toNat! - 1]!).splitOn "\t" | throw (.userError j)
    let t ← IO.FS.readFile s!"{d}/{f}"
    let r ← walked (read (if l == "1" then loud t else t) 0 views (mode == "c") junk.toNat! (aliases == "1")) ("@" ++ fn) ((args.splitOn ",").filterMap (·.toNat?)) words.toNat! (if junk == "257" then none else want.toNat?)
    return ← IO.println s!"{j}\t{if r.1 then "accepted" else "FAULT-long"}\t{junk}\t{aliases}\t{l}\t{r.2}"
  let (d, i, n) := (a.headD ".", (a.getD 1 "0").toNat!, (a.getD 2 "1").toNat!)
  let mut (file, count) := ("", 0)
  let mut R := #[]
  for (l, j) in (← IO.FS.lines s!"{d}/cases.tsv").zipIdx do
    let [f, mode, words, fn, args, want, _, _] := l.splitOn "\t" | throw (.userError l)
    if f ++ mode != file then
      file := f ++ mode; count := count + 1
      if count % n == i then
        let t ← IO.FS.readFile s!"{d}/{f}"
        let c := mode == "c"
        R := #[read t 0 views c 0, read t 0 views c 165, read t 0 views c 0 !c, read (loud t) 0 views c 0, read (loud t) 0 views c 257]
    if count % n == i then
      let x := if args == "" then [] else (args.splitOn ",").map String.toNat!
      let r := (R.take 4).map (outcome · ("@" ++ fn) x words.toNat!)
      let unseen ← if r[0]!.isNone || f.startsWith "made/op" || f.startsWith "made/icmp" then pure true else (·.1) <$> walked R[4]! ("@" ++ fn) x words.toNat! none
      IO.println s!"{j + 1}\t{verdict want r[0]! r[1]! r[2]! r[3]! unseen}\t{"\t".intercalate (r.toList.map (·.elim "stuck" toString))}\t{unseen}"
      (← IO.getStdout).flush
