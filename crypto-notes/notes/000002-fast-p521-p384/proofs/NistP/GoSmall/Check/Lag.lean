import NistP.GoSmall.Check.LagCalls
import NistP.GoSmall.Check.Divide
import NistP.GoSmall.Check.Passes
/-!
# divideNEON in parts, and the checks (not trusted: Asm/Lag.lean)

A group is an inner batch of divsteps.  The state between groups has 44 words: l, the matrix u, v, q, r, the counter, and the word for the test.
-/
namespace NistP.GoSmall.Asm.Lag
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
open NistP.Cert.Inv.Neon NistP.GoSmall.Asm.Divide

def step : Fn := mk 3 fun x => do
  let s ← op .xor (x 0) (← op .sar (x 2) (.c 63))
  let odd ← isZero (← op .eqz (← bits (x 1) 0 1) (.c 0))
  let half ← asr (x 1) 1
  let keep ← isZero (← op .mux odd (← bits (x 2) 63 1) (.c 0))
  pure [← op .mux keep (x 0) (← op .xor half (num (-1))), ← op .sub half (← op .mux odd s (.c 0)),
    ← op .mux keep (← op .sub (x 2) (.c 1)) (← op .sub (num (-2)) (x 2))]
def steps : Fn := ⟨3, chained 3 (.replicate 30 0) 3 (nodes 0 3), nodes 90 3⟩

/-- A half of a word of l, without the alternating-bit mask. -/
def bare (a : Atom) (h : Nat) : B Atom := do bits (← op .xor a (.c 0x5555555555555555)) (32 * h) 32
/-- The low limbs after the update, from the matrix and two words. -/
def low : Fn := mk 6 fun x => do
  let f ← op .or (← bare (x 4) 0) (← up (← bare (x 5) 0) 30 32)
  let g ← op .or (← bare (x 4) 1) (← up (← bare (x 5) 1) 30 32)
  pure [← bits (← dot (x 0) f (x 1) g) 30 30, ← bits (← dot (x 2) f (x 3) g) 30 30]

def group : Fn := mk 3 fun x => do
  let newton (i : Atom) := do op .mul i (← op .sub (.c 2) (← op .mul (x 0) i))
  let i ← newton (← newton (← newton (← op .xor (← op .add (x 0) (← up (x 0) 1 63)) (.c 2))))
  let s ← app 1 [← bits (x 0) 1 63, ← op .or (x 1) (num (2 ^ 61)), x 2] 3
  let a ← op .add (num (2 ^ 30)) (← up (s 0) 1 63)
  let v ← asr a 31
  let r ← asr (← op .add (num (2 ^ 30)) (s 1)) 31
  let column (z w : Atom) := do s32 (← mul32 (← op .sub z (← op .mul (x 1) w)) i)
  pure [← column (← cat [⟨num (2 ^ 30), 0, 31⟩, ⟨a, 1, 33⟩]) v, v, ← column (← up (s 1) 30 34) r, r, s 2]

/-- The multiple of m, from two entries, the lowest limbs of d and e, and −1/m. -/
def multiple : Fn := mk 5 fun x => do pure [← bits (← mul32 (← op .add (← t32 (← mul32 (x 0) (x 2))) (← mul32 (x 1) (x 3))) (x 4)) 0 30]

/-- A column: entries and multiple, the sum below, and a limb each of a, b and m. -/
def limb : Fn := mk 7 fun x => do
  let times (a b : Atom) := do op .mul (← s32 a) (← s32 b)
  pure [← op .add (← op .add (← op .add (← times (x 0) (x 4)) (← times (x 1) (x 5))) (← times (x 2) (x 6))) (← op .sar (x 3) (.c 30))]
/-- What is dropped, then the limbs. -/
def lane : Fn := mk 57 fun x => do
  let mut (c, out) := (Atom.c 0, [])
  for k in List.range 18 do
    c := (← app 5 ([x 0, x 1, x 2, c] ++ run x (3 + 3 * k) 3) 1) 0
    out := out ++ [← bits c 0 30]
  pure (out ++ [← bits c 30 32])

def veil : Fn := mk 1 fun x => do pure [← op .xor (x 0) (.c 0x5555555555555555)]
def pair : Fn := mk 2 fun x => do pure [← cat [⟨x 0, 0, 32⟩, ⟨x 1, 0, 32⟩]]

/-- The state, then m and −1/m. -/
def pass : Fn := mk 55 fun x => do
  let l ← app 2 (run x 38 4 ++ [x 2, x 4]) 2
  let g ← app 3 [l 0, l 1, x 42] 5
  let y ← (List.range 36).mapM fun i => do pure ((← app 7 [x (2 + i)] 1) 0)
  let half (i h : Nat) := bits (y.getD i (.c 0)) (32 * h) 32
  let lanes ← (List.range 4).mapM fun j => do
    let (u, v) := (x (38 + 2 * (j % 2)), x (39 + 2 * (j % 2)))
    let t ← if j < 2 then pure (.c 0) else do pure ((← app 4 [u, v, ← half 1 0, ← half 1 1, x 54] 1) 0)
    let rows ← (List.range 18).mapM fun k => do pure [← half (2 * k + j / 2) 0, ← half (2 * k + j / 2) 1, ← bits (x (44 + k / 2)) (32 * (k % 2)) 32]
    app 6 (u :: v :: t :: rows.flatten) 19
  let z ← (List.range 38).mapM fun i => do pure ((← app 8 [lanes.getD (i % 2 * 2) .n (i / 2), lanes.getD (i % 2 * 2 + 1) .n (i / 2)] 1) 0)
  let any ← (List.range 18).foldlM (fun a k => op .or (z.getD (2 * k + 2) a) a) (z.headD (.c 0))
  pure ((← z.mapM fun w => do pure ((← app 7 [w] 1) 0)) ++ run g 0 5 ++ [any])

def start : Fn := ⟨49, [], nodes 0 38 ++ [num (2 ^ 30), .c 0, .c 0, num (2 ^ 30), num (-1), .c 0]⟩
def test : Fn := mk 44 fun x => do pure [← isZero (← op .eqz (← bits (x 43) 32 32) (.c 0))]

/-- A group does not read the word for the test. -/
def core : Fn := ⟨54, [.app 9 (nodes 0 43 ++ .c 0 :: nodes 43 11) 44], nodes 54 44⟩
def outer : Fn := ⟨55, [.cat [⟨.n 53, 0, 32⟩], .app 13 (nodes 0 43 ++ nodes 44 9 ++ [.n 55, .n 54]) 44], nodes 56 44⟩

def table : Table := [step, steps, low, group, multiple, limb, lane, veil, pair, pass, start, test, ⟨55, [], nodes 0 38⟩, core, outer].map some
def inlined : Trie Fn := pickTable (· != 13) table 0

def passJob (p : Program) (steps : Nat) : Job :=
  let nD := p.data.length
  let state := (List.range 38).map (Place.cell (nD + 1)) ++ [12, 13, 14, 15, 4].map (.reg <| A64.xLoc ·) ++ [.reg (Loc.v 31 0)]
  let both (r : Nat) (v : W) := [(Place.reg (Loc.v r 0), Val.c v), (.reg (Loc.v r 1), .c v)]
  { entry := label p "divideneon_0", regions := [⟨nD + 1, 0, 304, true⟩, ⟨nD + 2, 0, 76, false⟩], aligns := []
    pre := [(.reg (A64.xLoc 0), .ptr (nD + 1) 0), (.reg (A64.xLoc 1), .ptr (nD + 2) 0), (.reg (A64.xLoc 20), .c (-2))] ++
      both 25 0x5555555555555555 ++ both 29 0x3fffffff3fffffff ++
      (state.dropLast.zipIdx.map fun e => (e.1, .inp e.2)) ++ (List.range 10).map (fun i => (.cell (nD + 2) i, .inp (43 + i))) ++ [(.reg (Loc.v 30 0), .inp 53)]
    nArg := 54, pub := [], outs := state, steps, uses := [] }

def passOk (p : Program) (c : Contract) (steps : Nat) : Bool :=
  (check p (passJob p steps)).any fun r => r.1 == c && noAsserts r.2 && r.2.nIn == 54 && sameFn inlined 8 r.2 core

def loop : Passes := ⟨49, 44, 38, 10, 14, 11, 12, List.range' 38 11, false, true⟩
def secretOk (p : Program) (c : Contract) (N steps : Nat) : Bool :=
  loop.whole p inlined (lagCall p.data.length (label p "divideneon") N false) [⟨13, c, 54, 44⟩] N steps
def shownOk (p : Program) (c : Contract) (N : Nat) (steps : List Nat) : Bool :=
  loop.early p inlined (lagCall p.data.length (label p "divideneon") N true) [⟨13, c, 54, 44⟩] N false steps

end NistP.GoSmall.Asm.Lag
