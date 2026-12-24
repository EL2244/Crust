import NistP.Small.Check.Port
import NistP.Edge.System
import Isa.Word.Text
/-! smallp nest|units|head LOWERED ARCH F CODE H X T D ..: the turns for renest; the word functions of the units (JOBS DUMP); the curve that Curve::new leaves (PAD CPU).  Not trusted. -/
open NistP.Edge NistP.Edge.Sym Isa NistP.Word Isa.Word NistP.Small NistP.Small.Rust

def last : Code → Code | .seq _ b => last b | c => c
def only : Code → Bool | .seq .unset b | .seq (.call (.fn ".end") _) b | .seq (.seq (.call (.fn ".end") _) (.call (.fn ".end") _)) b => only b | .seq .. => false | _ => true

def main (a : List String) : IO UInt32 := do
  let how :: ll :: arch :: f :: code :: h :: x :: t :: d :: rest := a | throw (.userError "arguments")
  let text ← IO.FS.readFile ll
  let heads ← ["machine.h", "fastp.h", "words.h", "comb.h"].mapM fun h => do pure (h, ← IO.FS.readFile s!"{code}/{h}")
  let L := if f == "384" then 6 else 9
  let prog (nest : Nat × Nat × Nat × Nat) (d : Nat → String) := Port.program text arch f L nest 0 (heads ++ C.system) d
  let nest := (h.toNat!, x.toNat!, t.toNat!, d.toNat!)
  if how == "head" then
    let [pad, cpu] := rest | return 2
    let some l := made (Port.idle (prog nest (maker (if L == 6 then 48 else 66) cpu.toNat! pad.toNat! "fastp_none"))) "fastp_new" (ownWords + 1 + storeWords) | throw (.userError "stuck")
    let hex (l : List Nat) := " ".intercalate (l.map fun x => String.ofList (Nat.toDigits 16 x))
    let n := (Llvm.read text 0 fun _ _ => none).2.1
    let c := (l.drop 1).take ownWords
    let length := c.getD (c.idxOf (n * 2 ^ 32 + 8 * (pad.toNat! + (8 - pad.toNat!) % 8)) + 1) 0
    IO.println s!"{cpu} {hex c}\n{hex ((l.drop (ownWords + 1)).take length)}"
    return 0
  let (fns, js) := Text.parseJobs (← IO.FS.readFile rest.head!)
  if how == "nest" then      -- the turn that ends in a choice between a jump and a turn that only jumps
    let F := ((Llvm.read text 0 (Port.views (Port.units f L) 0)).1.funcs.lookup (q "modulus::inverse")).getD ⟨0, 0, .stop⟩
    let .seq _ (.seq _ (.seq _ (.loop C _))) := F.body | return 1
    for d in [1:80] do
      if let .ite _ a b := last (Port.turnOf F.params d C) then if let (.set _ (.num x), .set _ (.num t), true) := (last a, last b, only a && only b) then
        if let (.set _ (.num h), true) := (last (Port.turnOf F.params t C), only (Port.turnOf F.params t C)) then IO.println s!"{h} {x} {t} {d}"; return 0
    return 1
  let B := Text.base (prog nest fun _ => "")
  let mut T : Table := fns.map fun _ => none
  let mut sums := []
  let mut bad : UInt32 := 0
  for j in js do
    if (fnAt T j.sum.id).isNone then T := T.set j.sum.id (extract B sums j.sum)
    if !checkJob B T sums j then bad := 1; IO.eprintln s!"FAILED {fns[j.sum.id]!}"
    sums := sums ++ [j.sum]
  -- parts: the negation, and the product before its last reduction
  let D := Dump.parse (← IO.FS.readFile rest[1]!)
  let fn (n : String) := (fnAt T (fns.idxOf n)).getD default
  let neg := normAt false .nil 0 (fn "flip") L (Text.fixArgs (L + 1) [(L, 1)])
  let w := fn "wmul"
  let cut := match w.body.getLast? with
    | some (.app _ l _) => { w with body := w.body.dropLast, outs := l.take 9 }
    | _ => w
  let front := normAt false .nil 0 cut 18 (Text.fixArgs 28 ((List.range 10).map fun i => (18 + i, .ofNat 64 (D.constants.getD (40 + i) 0))))
  let all := fns.zip T ++ [("neg", neg.bind (flatten .nil 0)), ("front", front.bind (flatten .nil 0))]
  IO.print (String.join (all.zipIdx.map fun ((n, g), i) => fnText i n (g.getD default)))
  return bad
