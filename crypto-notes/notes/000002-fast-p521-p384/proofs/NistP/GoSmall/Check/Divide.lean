import NistP.GoSmall.Check.DivideCalls
import NistP.GoSmall.Check.Passes
import NistP.Cert.Inv.ByteDefs
/-!
# The inversion with IFMA (_asm/inverse.go) in parts, one lane a word, and the checks (not trusted: Asm/Divide.lean)

A pass is a batch of divsteps, a group an inner batch.  The state between passes has 60 words: x, the two rows of the matrix, the first words of the next group, the counter and what waits.
-/
namespace NistP.GoSmall.Asm.Divide
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
open NistP.Cert.Inv NistP.Cert.Inv.Neon

def app (f : Nat) (args : List Atom) (k : Nat) : B (Nat → Atom) := do let i ← put (.app f args k); pure fun j => .n (i + j)
def mad (o : Op) (s a b : Atom) : B Atom := do op .add s (← op o a b)
def run (x : Nat → Atom) (a n : Nat) : List Atom := (List.range n).map fun i => x (a + i)

/-- 1/f0 modulo 2^32, from the word of f. -/
def inverse : Fn := mk 1 fun x => do
  let t ← bits (x 0) 6 58
  let newton (i : Atom) := do op .mul32u i (← op .sub (.c 2) (← op .mul32u i t))
  pure [← newton (← newton (← newton (← op .xor (← op .add (← op .add t t) t) (.c 2))))]

/-- From g0, 1/f0 and the bits above the group. -/
def gamma : Fn := mk 4 fun x => do pure [← up (← op .sub (x 3) (← op .mul32u (← op .mul32u (x 1) (x 0)) (x 2))) 6 58]

def marked (g : Atom) : B Atom := cat [⟨g, 0, 31⟩, ⟨.c (2 ^ 31), 0, 32⟩]
/-- The next words, from the last ones and γ. -/
def joint : Fn := mk 3 fun x => do
  let v ← op .sar (← op .add (x 0) (num (2 ^ 36))) (.c 37)
  let r ← op .sar (← op .add (x 1) (num (2 ^ 37))) (.c 38)
  let c ← t32 (x 2)
  pure [← bits (← op .add (← t32 (x 0)) (← t32 (← op .mul (← t32 v) c))) 0 30, ← marked (← op .add (x 1) (← up (← op .mul (← t32 r) c) 1 32))]

/-- A row of the matrix of a group and what is left of the number, from a last word, g0 and 1/f0. -/
def column : Fn := mk 3 fun x => do
  let v ← op .sar (← op .add (x 0) (num (2 ^ 37))) (.c 38)
  let rest ← op .sar (← up (x 0) 26 38) (.c 33)
  let u ← op .mul32u (← op .sub (← up rest 24 40) (← op .mul32u (x 1) v)) (x 2)
  pure [← op .sar (← up u 32 32) (.c 32), v, rest]

/-- The words of f and g, the counter and the bits above: the next words, the counter, and the two columns. -/
def group : Fn := mk 5 fun x => do
  let i ← app 5 [x 0] 1
  let g ← bits (x 1) 7 57
  let s ← app 3 [x 0, x 1, x 2, .c 0] 4
  let j ← app 7 [s 0, s 1, (← app 6 [g, i 0, x 3, x 4] 1) 0] 2
  let a ← app 8 [← op .add (s 0) (s 0), g, i 0] 3
  let b ← app 8 [s 1, g, i 0] 3
  pure ([j 0, j 1, s 2] ++ run a 0 3 ++ run b 0 3)

def above : Fn := mk 2 fun x => do pure [← op .or (← bits (x 0) 28 36) (← up (x 1) 20 44)]
/-- The bits above the second group, from a column and bits 24 to 71 of f and g. -/
def window : Fn := mk 5 fun x => do pure [← bits (← mad .mul52lo (← mad .mul52lo (x 2) (x 0) (x 3)) (x 1) (x 4)) 24 40]

def entry : Fn := mk 4 fun x => do pure [← op .add (← op .add (← op .mul32s (x 0) (x 1)) (← op .mul32s (x 2) (x 3))) (num (2 ^ 48))]

/-- The multiple and the carry, from the lowest limbs, the entries and −1/m. -/
def begin : Fn := mk 5 fun x => do
  let low ← mad .mul52lo (← op .mul52lo (x 0) (x 2)) (x 1) (x 3)
  pure [← bits (← op .mul52lo low (x 4)) 4 60, ← bits (← op .add low (num (2 ^ 52 - 1))) 52 12]

/-- The entries and the multiple, the carry, and two limbs each of a, b and m. -/
def limb : Fn := mk 10 fun x => do
  let high ← mad .mul52hi (← mad .mul52hi (← op .mul52hi (x 4) (x 0)) (x 5) (x 1)) (x 2) (x 6)
  let low ← mad .mul52lo (← mad .mul52lo (← mad .mul52lo (← op .sub (.c 0) (← op .add (x 5) (x 4))) (x 7) (x 0)) (x 8) (x 1)) (x 2) (x 9)
  let s ← op .add low (← up (← op .add high (x 3)) 4 60)
  pure [← bits s 0 52, ← op .sar s (.c 52)]

def fill : Fn := mk 1 fun x => do pure [← up (← op .sar (← up (x 0) 12 52) (.c 63)) 4 60]

/-- The entries, the multiple and the carry, then a, b and m, limb by limb. -/
def lane : Fn := mk 40 fun x => do
  let mut (c, out) := (x 3, [])
  for k in List.range 11 do
    let r ← app 13 ([x 0, x 1, x 2, c] ++ run x (4 + 3 * k) 6) 2
    (c, out) := (r 1, out ++ [r 0])
  pure (out ++ [(← app 14 [out.getLastD (.c 0)] 1) 0])

/-- The update of x, with the rows from r on, m from m on, −1/m, and a change of the multiple. -/
def updated (x : Nat → Atom) (r m : Nat) (i : Nat → Nat) (f : Atom → B Atom) : B (Nat → Atom) := do
  let l ← (List.range 4).mapM fun l => do
    let b ← app 12 [x l, x (l ^^^ 1), x (r + l), x (r + 4 + l), x (i l)] 2
    app 15 ([x (r + l), x (r + 4 + l), ← f (b 0), b 1] ++ (List.range 12).flatMap fun k => [x (4 * k + l), x (4 * k + (l ^^^ 1)), x (m + 4 * k + l)]) 12
  pure fun i => l.getD (i % 4) .n (i / 4)

def update (least : Nat) : Fn := mk 105 fun x => do
  pure (run (← updated x 96 48 (fun _ => 104) fun j => do
    if least = 0 then bits j 0 48 else op .add (← bits (← op .sub j (num least)) 0 48) (num least)) 0 48)

/-- The state, then m, and −1/m for each lane. -/
def pass : Fn := mk 112 fun x => do
  let y ← updated x 48 60 (108 + ·) pure
  let a ← app 16 [x 56, x 57, x 58, ← bits (y 0) 28 36, ← bits (y 1) 28 36] 9
  let (f, g) := (← app 9 [y 0, y 4] 1, ← app 9 [y 1, y 5] 1)
  let b ← app 16 [a 0, a 1, a 2, (← app 10 [a 3, a 4, a 5, f 0, g 0] 1) 0, (← app 10 [a 6, a 7, a 8, f 0, g 0] 1) 0] 9
  let c ← app 4 [b 2, x 59] 2
  let (u, r) := (← app 11 [a 3, b 3, a 6, b 4] 1, ← app 11 [a 4, b 6, a 7, b 7] 1)
  let (v, q) := (← app 11 [a 4, b 3, a 7, b 4] 1, ← app 11 [a 3, b 6, a 6, b 7] 1)
  pure (run y 0 48 ++ [u 0, r 0, u 0, r 0, v 0, q 0, v 0, q 0, b 0, b 1, c 0, c 1])

def start : Fn := mk 106 fun x => do
  pure (run x 0 48 ++ run x 96 8 ++ [← cat [⟨.c 0, 0, 2⟩, ⟨x 0, 0, 28⟩], ← marked (← up (x 1) 3 29), .c 128, .c 0])

/-- Not zero unless the limbs of g are. -/
def test : Fn := mk 60 fun x => do
  let z ← (List.range 10).foldlM (fun z k => op .or z (x (4 * k + 5))) (x 1)
  pure [← op .eqz z (.c 0)]

def table : Table := [Byte.next 0, Byte.next 1, Byte.next 2, Byte.steps 0 1 23, Byte.clamp, inverse, gamma, joint, column, above, window, entry, begin, limb, fill,
  lane, group, pass, start, test, ⟨112, [], nodes 0 56⟩, update 0, update (2 ^ 47)].map some
def loop : Passes := ⟨106, 60, 56, 18, 17, 19, 20, List.range' 48 48 ++ [104, 104, 104, 104], true, false⟩

/-! ## Checks -/

def label (p : Program) (s : String) : Nat := (p.labels.lookup ("Lgo_" ++ s)).getD 0
def lanes (r : Nat) : List Place := (List.range 4).map fun l => .reg (Loc.v r l)

def passJob (p : Program) (steps : Nat) : Job :=
  let nD := p.data.length
  let state := (List.range 48).map (Place.cell (nD + 1)) ++ lanes 2 ++ lanes 3 ++ [.reg 6, .reg 7, .reg 0, .cell nD 2]
  let each (r : Nat) (v : Val) := (lanes r).map (·, v)
  { entry := label p "divide_1", regions := [⟨nD, 0, 8, true⟩, ⟨nD, 16, 24, true⟩, ⟨nD + 1, 0, 384, true⟩, ⟨nD + 1, 384, 768, false⟩], aligns := []
    pre := [(.reg 4, .ptr nD 8), (.reg 8, .ptr (nD + 1) 0), (.reg 9, .c 1), (.reg 10, .c (-1)), (.reg (Loc.k 1), .c 10), (.reg Loc.mxcsr, .c 0x1fbf)] ++
      each 8 (.c 0) ++ each 9 (.c (2 ^ 52 - 1)) ++ each 20 (.c 2) ++ each 21 (.c (2 ^ 37)) ++ each 22 (.c (2 ^ 48)) ++
      (state ++ (List.range 48).map (fun i => Place.cell (nD + 1) (48 + i)) ++ lanes 10).zipIdx.map fun e => (e.1, .inp e.2)
    nArg := 112, pub := [], outs := state, steps, uses := [] }

def inlined : Trie Fn := pickTable (· != 17) table 0
/-- c is the contract of a pass. -/
def passOk (p : Program) (c : Contract) (steps : Nat) : Bool :=
  (check p (passJob p steps)).any fun r => r.1 == c && noAsserts r.2 && r.2.nIn == 112 && sameFn inlined 8 r.2 pass

/-- The part behind the setting of the flags. -/
def rest (c : Contract) (entry k : Nat) : Contract :=
  { c with entry, regions := c.regions.tail ++ [⟨(c.regions.headD default).base, 0, 8, true⟩, ⟨(c.regions.headD default).base, 16, 8 * k, true⟩]
           pre := c.pre.map fun | (.reg 4, .ptr b _) => (.reg 4, .ptr b 8) | (.reg 5, v) => (.cell (c.regions.headD default).base (k - 1), v) | e => e
           post := c.post.filter fun e => e.1 != .cell (c.regions.headD default).base 1 && c.post.lookup e.1 == some e.2 }

def divideRest (p : Program) (N : Nat) (shown : Bool) : Contract := rest (divideCall p.data.length 0 0x1fbf N shown) (label p "divide_0") 4
def updateRest (p : Program) (least : Nat) : Contract := rest (updateCall p.data.length 0 0x1fbf least) (label p "update_0") 3

def divideOk (p : Program) (c : Contract) (N : Nat) (shown : Bool) (steps heads : List Nat) : Bool :=
  (if shown then loop.early p inlined (divideRest p N true) [⟨17, c, 112, 60⟩] N true steps else loop.whole p inlined (divideRest p N false) [⟨17, c, 112, 60⟩] N (steps.headD 0)) &&
    headOk p (divideCall p.data.length (label p "divide") · N shown) (divideRest p N shown) 106 56 heads
def updateOk (p : Program) (least steps : Nat) (heads : List Nat) : Bool :=
  along p inlined (updateRest p least) [] [] ⟨106, [.app (if least = 0 then 21 else 22) (nodes 0 105) 48], nodes 106 48⟩ steps && headOk p (updateCall p.data.length (label p "update") · least) (updateRest p least) 106 48 heads

end NistP.GoSmall.Asm.Divide
