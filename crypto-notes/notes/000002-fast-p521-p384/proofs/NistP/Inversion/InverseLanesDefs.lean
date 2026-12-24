import NistP.Inversion.InverseWordDefs

/-!
# A packed group in two vector lanes, one for each column of the matrix (definitions)

Both lanes run the same steps on the low bits of `(-f, g)`; lane 0 carries the mark in `-f` and ends
with the first column of the matrix, lane 1 carries it in `g` and ends with the second.  Nothing has
to be recovered by division.  This file needs no library beyond Lean's core.
-/
namespace NistP.Inversion

/-- The step of `halvedStep` with the new `a` selected from the old `g`, which shortens the chain
where a three-input bit operation exists. -/
def laneStep (w : Regs Word) : Regs Word :=
  let o := -(w.g &&& 1)
  let c := sar w.c 63
  let h := sar w.g 1
  let s := c &&& o
  ⟨(~~~h &&& s) ||| (w.a &&& ~~~s), h - ((w.a ^^^ c) &&& o), (w.c ^^^ s) + word (-1)⟩

/-- `vpmadd52luq` in one lane: the low 52 bits of the product of the low 52 bits are added. -/
def madd52lo (acc a b : Word) : Word :=
  let m := word (2 ^ 52 - 1)
  acc + ((a &&& m) * (b &&& m) &&& m)

/-- The registers of the two lanes at the start of a group, from words `X, Y` whose low `N` bits are
those of `-f` (or `-f - 1`) and `g`. -/
def lanesInit (N : Nat) (X Y z : Word) : Regs Word × Regs Word :=
  let x := (X >>> 1) &&& word (2 ^ (N - 1) - 1)
  let y := Y &&& word (2 ^ N - 1)
  (⟨x ||| word (2 ^ (31 + N)), y, z⟩, ⟨x, y ||| word (2 ^ (32 + N)), z⟩)

/-- The end of a group: the matrix, and the words `X = -f' - 1`, `Y = g'` modulo a power of two. -/
structure LanesEnd where
  u : Word
  v : Word
  q : Word
  r : Word
  X : Word
  Y : Word
  deriving Repr, DecidableEq

/-- The joint; `h0 = (-f) / 2^N - 2^32` and `h1 = g / 2^N`. -/
def lanesFinish (a b : Regs Word) (h0 h1 : Word) : LanesEnd :=
  let u := sar (a.a + word (2 ^ 30)) 31
  let v := sar (b.a + word (2 ^ 30)) 31
  let q := sar (a.g + word (2 ^ 31)) 32
  let r := sar (b.g + word (2 ^ 31)) 32
  ⟨u, v, q, r, madd52lo 0 h1 v + madd52lo (a.a + a.a) h0 u, madd52lo 0 h1 r + madd52lo a.g h0 q⟩

/-- A whole group: the new counter word and the group's end. -/
def lanesGroup (N : Nat) (X Y z h0 h1 : Word) : Word × LanesEnd :=
  let a := Nat.repeat laneStep N (lanesInit N X Y z).1
  let b := Nat.repeat laneStep N (lanesInit N X Y z).2
  (a.c, lanesFinish a b h0 h1)

end NistP.Inversion
