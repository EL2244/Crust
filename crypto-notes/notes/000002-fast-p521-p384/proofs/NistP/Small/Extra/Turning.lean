import NistP.Small.Check.ExtraDecompress
import NistP.Small.Across.Stand
/-! # Calls on storage of the caller: what is known of it is laid over itself (part of the statements), and the aims of the check -/
namespace NistP.Small.Extra
open NistP.Edge NistP.Edge.Sym Across

/-- Words of parameter x from word at' on -/
structure Lay where
  x : Nat
  at' : Nat
  words : List Nat
  deriving Inhabited

def Lay.datum (l : Lay) : Nat × List Init := (8, l.words.map fun w => .val 8 (.int w))
/-- The copies from constant objects g, g + 1, .., then c -/
def laying : List Lay → Nat → Code → Code
  | [], _, c => c
  | l :: r, g, c => .seq (.copy true (at' l.x (8 * l.at')) (.glob g) (.num (8 * l.words.length))) (laying r (g + 1) c)

/-- Parameters: the output, the curve, the extra, the work area, the input -/
def turnSum (name : String) (out more inp : Nat) : Sum :=
  ⟨name, [.arr 0 true true, .arr 1 true true, .arr 2 true true, .arr 3 true true, .arr 4 true false],
    [⟨1, out, true⟩, ⟨8, 8 * curveWords, true⟩, ⟨8, 8 * more, true⟩, ⟨8, 8 * workWords, true⟩, ⟨1, inp, false⟩], false, true, 0, none⟩
def sixteen (n : Nat) : Code := .ret (calls "curve.c:sixteen" [.get 1, .get 2, .narrow (.get 3) (.num (8 * workWords)), .get 0, .get 4, .num n])
def sizing : Code := .ret (calls "curve.c:size_of" [.get 1, .get 2])
/-- With callers that lay the words of l, and these words as further constant objects: turn0 asks for the size, turn1 to turn16 decompress so many points. -/
def turning (P : Program) (l : List Lay) : Program :=
  ⟨(List.range 17).map (fun n => (s!"turn{n}", ⟨5, 5, laying l P.data.length (if n = 0 then sizing else sixteen n)⟩)) ++ P.funcs, P.data ++ l.map (·.datum)⟩
/-- The head of the curve, and the stamp and whole words of the extra, as the dump has them -/
def known' (D : Dump) (head : List Nat) : List Lay := ⟨1, 0, head.take (Text.known D head)⟩ :: ⟨2, 0, [head.getD stampAt 0]⟩ :: D.more.map fun x => ⟨2, x.1, x.2⟩
def layable (more : Nat) (l : List Lay) : Bool := l.all fun e => (e.x == 1 && e.at' + e.words.length ≤ curveWords && 8 * e.at' < 2 ^ 63 || e.x == 2 && e.at' + e.words.length ≤ more && 8 * e.at' < 2 ^ 63) && e.words.all (· < 2 ^ 64)

/-- The status, and n bytes -/
def byteWant (n : Nat) : List Arg := .data 0 [0] :: (List.range n).map fun j => .bits (1 + j) 0 8
def byteGiven (first size count : Nat) : List Given := (List.range count).flatMap fun j => (List.range size).map fun i => .bytes (first + size * j + i) (200 + j) i 1
def Lay.place (e : Lay) : Nat := curveWords * (e.x - 1) + e.at'
/-- The words of curve and extra: those that are laid, else the inputs from out on -/
def overlaid (out more : Nat) : List Lay → List Node
  | [] => (List.range' out (curveWords + more)).map .n
  | e :: r => let t := overlaid out more r; t.take e.place ++ (e.words.map (fun w => .c (.ofNat 64 w)) ++ t.drop (e.place + e.words.length))
def stays (out more : Nat) (l : List Lay) (outs : List Node) : Bool := sameNodes ((outs.drop out).take (curveWords + more)) (overlaid out more l)

/-- The tests, and the results; curve and extra stay. -/
def turnAims (out more : Nat) (l : List Lay) (late : BT) (π : List Bool) (outs : List Node) : List Aim :=
  let t := π.length
  [⟨some (outs.take t), [(0, fun _ => .full)], fun c s => Nat.blt t outs.length && c.gives (outs.take t) (testsWant t) (fun _ _ => false) (late.along false π) s⟩,
   ⟨none, [(0, fun _ => .full)], fun c s => stays out more l (outs.drop t) && c.gives (results t outs) (byteWant (((late.along true π).map (·.2.length - 1)).getD 0)) (fun _ _ => false) (late.along true π) s⟩]
/-- sixteen leaves its output as it is if it fails. -/
def lifted {α δ : Type} (S : SmallBase.Trace.Sig α δ) (K : Consts) (l : List Lot) : SmallBase.Trace.RTree δ := lifting S K (Expect.status S 1) l []

end NistP.Small.Extra
