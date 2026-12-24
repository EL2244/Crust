import NistP.GoSmall.Check.Divide
import NistP.GoSmall.Check.Divide30Calls
/-!
# The inversion for AVX2 (_asm/avx2_inverse.go) in parts, one lane a word, and the checks (not trusted: Asm/Divide30.lean)

A pass is a batch of divsteps, a group an inner batch.  The state between passes has 93 words: below and x, the two rows of the matrix, the first words of the next group, the counter, what waits, and the word for the test.
-/
namespace NistP.GoSmall.Asm.Divide30
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
open NistP.Cert.Inv NistP.Cert.Inv.Neon
open Divide (app mad run inverse gamma marked label lanes)

/-- The two entries of a row, times 64 in the low halves, from a last word, g0 and 1/f0. -/
def column : Fn := mk 3 fun x => do
  let v ← op .sar (← s32 (← bits (← op .add (x 0) (num (2 ^ 37))) 32 32)) (.c 6)
  let u ← op .mul32u (← op .sub (← cat [⟨.c 0, 0, 24⟩, ⟨x 0, 7, 40⟩]) (← op .mul32u (x 1) v)) (x 2)
  pure [← cat [⟨.c 0, 0, 6⟩, ⟨u, 0, 26⟩, ⟨.c 0, 0, 6⟩, ⟨u, 32, 26⟩], ← up v 6 26]

/-- The words of f and g, the counter and the bits above: the next words, the counter, and the two rows. -/
def group : Fn := mk 5 fun x => do
  let i ← app 5 [x 0] 1
  let g ← bits (x 1) 7 57
  let s ← app 3 [x 0, x 1, x 2, .c 0] 4
  let j ← app 7 [s 0, s 1, (← app 6 [g, i 0, x 3, x 4] 1) 0] 2
  let a ← app 8 [← op .add (s 0) (s 0), g, i 0] 2
  let b ← app 8 [s 1, g, i 0] 2
  pure [j 0, j 1, s 2, a 0, a 1, b 0, b 1]

def above : Fn := mk 2 fun x => do pure [← op .or (← bits (x 0) 24 40) (← up (x 1) 6 58)]

def products (a b u v : Atom) : B Atom := do op .add (← op .mul32s a u) (← op .mul32s b v)
def multiple : Fn := mk 5 fun x => do pure [← op .mul32u (← products (x 2) (x 3) (x 0) (x 1)) (x 4)]

/-- The entries and the multiple, the carry, and a limb each of a, b and m. -/
def limb : Fn := mk 7 fun x => do
  let s ← op .add (x 3) (← op .add (← products (x 4) (x 5) (x 0) (x 1)) (← op .add (← op .mul32u (x 2) (x 6)) (num (2 ^ 62 - 2 ^ 32))))
  pure [← bits s 0 30, ← bits s 30 34]

/-- The entries and the multiple, then a, b and m, limb by limb. -/
def column30 : Fn := mk 60 fun x => do
  let mut (c, out) := (num (2 ^ 32), [])
  for k in List.range 19 do
    let r ← app 11 ([x 0, x 1, x 2, c] ++ run x (3 + 3 * k) 3) 2
    (c, out) := (r 1, out ++ [r 0])
  pure (out ++ [← op .sub c (num (2 ^ 32))])

/-- The update, with the rows from r on, m from m on, −1/m from i on, and a change of the multiple. -/
def updated (x : Nat → Atom) (r m i : Nat) (f : Nat → Atom → B Atom) : B (Nat → Atom) := do
  let l ← (List.range 4).mapM fun l => do
    let b ← app 10 [x (r + l), x (r + 4 + l), x (4 + l), x (4 + (l ^^^ 1)), x (i + l)] 1
    app 12 ([x (r + l), x (r + 4 + l), ← f l (b 0)] ++ (List.range 19).flatMap fun k => [x (4 + 4 * k + l), x (4 + 4 * k + (l ^^^ 1)), x (m + 4 * k + l)]) 20
  pure fun i => l.getD (i % 4) .n (i / 4)

def update (least : Nat) : Fn := mk 168 fun x => do
  pure (run (← updated x 156 80 164 fun l j => do
    if least = 0 ∨ l < 2 then bits j 0 30 else op .add (← bits (← op .sub j (num least)) 0 30) (num least)) 0 80)

def any : Fn := mk 20 fun x => do pure [← (List.range 19).foldlM (fun z k => op .or z (x (k + 1))) (x 0)]

/-- The state but for its last word, then m and −1/m. -/
def pass : Fn := mk 172 fun x => do
  let y ← updated x 80 92 168 fun _ j => bits j 0 30
  let a ← app 14 [x 88, x 89, x 90, (← app 9 [y 4, y 8] 1) 0, (← app 9 [y 5, y 9] 1) 0] 7
  let c ← app 4 [a 2, x 91] 2
  pure (run y 0 80 ++ [a 3, a 6, a 3, a 6, a 4, a 5, a 4, a 5, a 0, a 1, c 0, c 1, (← app 13 ((List.range 20).map fun k => y (4 * k + 1)) 1) 0])

def start : Fn := mk 168 fun x => do
  pure (run x 0 80 ++ run x 156 8 ++ [← up (x 4) 6 24, ← marked (← up (x 5) 7 24), .c 128, .c 0, .c 0])

def test : Fn := mk 93 fun x => do pure [← op .eqz (x 92) (.c 0)]
def turn : Fn := ⟨173, [.app 17 (nodes 0 92 ++ nodes 93 80) 93], nodes 173 93⟩

def table : Table := [Byte.next 0, Byte.next 1, Byte.next 2, Byte.steps 0 1 23, Byte.clamp, inverse, gamma, Divide.joint, column, above, multiple, limb,
  column30, any, group, ⟨173, [], nodes 0 88⟩, test, pass, start, turn, update 0, update (2 ^ 29)].map some
def loop : Passes := ⟨169, 93, 88, 18, 19, 16, 15, List.range' 80 76 ++ List.range' 164 4, true, false⟩

/-! ## Checks -/

def passJob (p : Program) (steps : Nat) : Job :=
  let nD := p.data.length
  let state := (List.range 80).map (Place.cell (nD + 1)) ++ lanes 2 ++ lanes 3 ++ [.reg 6, .reg 7, .reg 0, .cell nD 2]
  { entry := label p "divide30_1", regions := [⟨nD, 0, 8, true⟩, ⟨nD, 16, 24, true⟩, ⟨nD + 1, 0, 640, true⟩, ⟨nD + 1, 640, 1248, false⟩, ⟨nD + 1, 1312, 1344, false⟩], aligns := []
    pre := [(.reg 4, .ptr nD 8), (.reg 8, .ptr (nD + 1) 0), (.reg 9, .c 1), (.reg 10, .c (-1)), (.reg Loc.mxcsr, .c 0x1fbf)] ++
      (state ++ (List.range' 80 76 ++ List.range' 164 4).map (Place.cell (nD + 1))).zipIdx.map fun e => (e.1, .inp e.2)
    nArg := 172, pub := [], outs := state ++ [.reg (Loc.v 6 1)], steps, uses := [] }

def inlined : Trie Fn := pickTable (· != 17) table 0
/-- c is the contract of a pass. -/
def passOk (p : Program) (c : Contract) (steps : Nat) : Bool :=
  (check p (passJob p steps)).any fun r => r.1 == c && noAsserts r.2 && r.2.nIn == 172 && sameFn inlined 8 r.2 pass

def divideRest (p : Program) (N : Nat) (shown : Bool) : Contract := Divide.rest (divide30Call p.data.length 0 0x1fbf N shown) (label p "divide30_0") 4
def updateRest (p : Program) (least : Nat) : Contract := Divide.rest (update30Call p.data.length 0 0x1fbf least) (label p "update30_0") 3

def divideOk (p : Program) (c : Contract) (N : Nat) (shown : Bool) (steps heads : List Nat) : Bool :=
  (if shown then loop.early p inlined (divideRest p N true) [⟨17, c, 172, 93⟩] N true steps else loop.whole p inlined (divideRest p N false) [⟨17, c, 172, 93⟩] N (steps.headD 0)) &&
    headOk p (divide30Call p.data.length (label p "divide30") · N shown) (divideRest p N shown) 169 88 heads
/-- The paths of the exit from number a on, m of them. -/
def partOk (p : Program) (c : Contract) (N a m : Nat) (steps : List Nat) : Bool :=
  allWith (fun x k => along p inlined (divideRest p N true) [⟨17, c, 172, 93⟩] (jumps true x) (loop.fn x) k) (((loop.paths N).drop a).take m) (steps.drop a)
def updateOk (p : Program) (least steps : Nat) (heads : List Nat) : Bool :=
  along p inlined (updateRest p least) [] [] ⟨169, [.app (if least = 0 then 20 else 21) (nodes 0 168) 80], nodes 169 80⟩ steps && headOk p (update30Call p.data.length (label p "update30") · least) (updateRest p least) 169 80 heads

end NistP.GoSmall.Asm.Divide30
