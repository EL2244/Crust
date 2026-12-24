import NistP.GoSmall.Check.Linear
import NistP.GoSmall.Check.Divide
/-! # Searches for what the checks are given: places in the code and numbers of steps.  No proof looks into them; their results are written out. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- The number of steps to the exit, or 0 if it is not found among the first `most`. -/
def stepsTo (p : Program) (j : Job) (exit : Val) (most := 100000) : Nat := Id.run do
  let g := j.cfg p
  let some S0 := j.init p | return 0
  let mut (S, G) := (S0, Guard.init j S0)
  for n in [1:most] do
    let some (S', G') := runG g 1 S G | return 0
    (S, G) := (S', G')
    if toVal j.nArg S.rip == exit then return n
  return 0

def stepsOf (p : Program) (c : Contract) (uses : List Use := []) : Nat := stepsTo p (jobOf c 0 uses) c.exit

def ran (p : Program) (j : Nat → Job) (exit : Val) : Contract × Fn := (check p (j (stepsTo p (j 0) exit))).getD default

/-- The first part ends behind the last lea from rax, which holds w, before the first label or call. -/
def Split.find (p : Program) (c : Contract) (w : Nat) (offs : List (Nat × Nat)) (keep : List (Loc × Nat) := []) : Split :=
  let leas := ((p.code.zipIdx.drop c.entry).filterMap fun
    | ({ mn := .s .lea, ops := [.r d _, .mem a], .. }, i) => if a.base == some 0 then some (d, i) else none
    | _ => none).take offs.length
  let S : Split := ⟨(leas.getLastD default).2 + 1, w, offs, leas.map (·.1), keep, (leas.getLastD default).2 + 1 - c.entry, 0⟩
  let h := ((check p (S.job p.data.length c S.head)).getD default).1
  { S with tail := stepsOf p (S.rest p.data.length c h.post) }

/-- The body of the loop runs from the target of the jump back to the instruction before the count is lowered. -/
def Three.find (p : Program) (entry : Nat) (groups limbs : List Nat) : Three :=
  let nD := p.data.length
  let (head, back) := ((p.code.zipIdx.drop entry).findSome? fun (x, k) => x.ops.findSome? fun | .label (.code i) => some (i, k) | _ => none).getD default
  let two (rs : List Nat) := rs.flatMap fun r => [Place.reg (Loc.v r 0), .reg (Loc.v r 1)]
  let job (l : Nat) : Job :=
    { entry := head, regions := [⟨nD, 0, 96, false⟩], aligns := [], nArg := 32, pub := [], outs := two [0, 1, 2, 3, 4, 5, 24, 25], steps := back - 1 - head, uses := []
      pre := [(.reg (A64.xLoc 1), .ptr nD 0), (.reg (A64.xLoc 6), .c (.ofNat 64 (32 * l - 64)))] ++ (two [28]).map (·, .c 0x0101010101010101) ++
        (two [0, 1, 2, 3, 4, 5, 24, 25, 26, 27] ++ (List.range 12).map (Place.cell nD)).zipIdx.map fun e => (e.1, .inp e.2) }
  let use (l : Nat) : Use := let (c, g) := (check p (job l)).getD default; ⟨0, c, g.nIn, g.outs.length⟩
  let g := ((check p (job (limbs.headD 0))).getD default).2
  let memo (j : Nat) : Memo :=
    let outs := [6 * (j / 2) + j % 2, 6 * (j / 2) + j % 2 + 2, 6 * (j / 2) + j % 2 + 4, 12 + j]
    let body := needed g outs
    ⟨12 + j, 16 + j, outs, ((List.range 64 ++ List.range' 193 63).flatMap fun c => (List.range 4).map (c, ·)).foldl (fun t (c, r) =>
      let (x, y) : W × W := (.ofNat 64 (c * 0x0101010101010101), .ofNat 64 (0x0706050403020100 + 8 * r * 0x0101010101010101))
      t.set (Memo.key x y) (x, y, (g.pick outs).outs.map (atomK 32 (runK 32 ⟨0, 0, 0, 0⟩ default body ((Trie.nil.set (12 + j) (.c x)).set (16 + j) (.c y)))))) .nil⟩
  let steps (l : Nat) := groups.map fun n => stepsOf p (threeCall nD entry n l) [use l]
  ⟨g, (List.range 4).map memo, (groups.zip (steps (limbs.headD 0))).map fun (n, k) => (underWith p [use (limbs.headD 0)] (threeCall nD entry n (limbs.headD 0)) k).getD default,
    limbs.map fun l => (job l, steps l)⟩

def entryOf (p : Program) (name : String) : Nat := (p.labels.lookup name).getD 0

def Passes.find (L : Passes) (p : Program) (c : Contract) (us : List Use) (N : Nat) (taken : Bool) : List Nat :=
  (L.paths N).map fun x => stepsTo p { jobOf c 0 us with path := jumps taken x } c.exit
def headFind (p : Program) (c : Nat → Contract) (r : Contract) (nIn n : Nat) : List Nat := (List.range 64).map fun m => stepsOf p (c (0x1f80 + m)) [⟨0, r, nIn, n⟩]
namespace Divide
/-- A pass ends at the first test. -/
def passFind (p : Program) : Contract × Nat :=
  let k := stepsTo p (passJob p 0) (.code (label p "divide_1" + (p.code.drop (label p "divide_1")).findIdx (·.mn == .s .test)))
  (((check p (passJob p k)).getD default).1, k)
def restFind (p : Program) (c : Contract) (N : Nat) (shown : Bool) : List Nat :=
  if shown then loop.find p (divideRest p N true) [⟨17, c, 112, 60⟩] N true else [stepsOf p (divideRest p N false) [⟨17, c, 112, 60⟩]]
def divideHeads (p : Program) (N : Nat) (shown : Bool) := headFind p (divideCall p.data.length (label p "divide") · N shown) (divideRest p N shown) 106 56
def updateHeads (p : Program) (least : Nat) := headFind p (updateCall p.data.length (label p "update") · least) (updateRest p least) 106 48
end Divide

end NistP.GoSmall.Asm
