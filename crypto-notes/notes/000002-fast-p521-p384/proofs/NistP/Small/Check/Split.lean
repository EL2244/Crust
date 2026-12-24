import NistP.Small.Check.Judge
/-! # Lookups in tables of halves (c/avx2.c; not trusted: Small/Words/Avx2.lean) -/
namespace NistP.Small
open Isa Isa.Sym NistP.Word

/-- The word with the low half of word j of entry i, of L words; the high half lies two words on. -/
def splitAt (i j : Nat) (L := 10) : Nat := 4 * (i / 4 * L + j) + i % 4 / 2

/-- Word j of entry d / 2, negated if asked and d is odd, in the last of the nodes from n on. -/
def Seek.splitBody (s : Seek) (planes n d j : Nat) : List Stmt :=
  let w := splitAt (d / 2) j planes
  .cat [⟨.n (s.table.getD w 0), 32 * (d / 2 % 2), 32⟩, ⟨.n (s.table.getD (w + 2) 0), 32 * (d / 2 % 2), 32⟩] :: if s.bias.isSome ∧ d % 2 = 1 then
    [.op .xor (.n n) (.c (-1)) (.c 0), .cat [⟨.n (n + 1), 0, 32⟩], .op .sub (.n (n + 2)) (.c 0xffffffff) (.c 0),
      .cat [⟨.n (n + 1), 32, 32⟩], .op .sub (.n (n + 4)) (.c 0xffffffff) (.c 0), .cat [⟨.n (n + 3), 0, 32⟩, ⟨.n (n + 5), 0, 32⟩]] else []

def Seek.splitFn (s : Seek) (planes nIn d : Nat) : Fn :=
  let w := if s.bias.isSome ∧ d % 2 = 1 then 6 else 0
  ⟨nIn, (List.range planes).flatMap fun j => s.splitBody planes (nIn + (w + 1) * j) d j, (List.range planes).map fun j => .n (nIn + (w + 1) * j + w)⟩

def Seek.splitOk (planes : Nat) (f : Fn) (s : Seek) : Bool :=
  s.out + planes ≤ f.outs.length && s.table.all (· < f.nIn) && 0 < s.size && s.size % 4 == 0 && s.table.length == planes * s.size && s.wide == 16 && s.digit < f.nIn &&
  match flattenBytes (f.pick (List.range' s.out planes)) with
  | some h => h.nIn == f.nIn && wfBody h.nIn h.body &&
    let base := SEnv.setAll .nil 0 f.nIn (nodesFrom 0 f.nIn)
    allBelow (fun d => wfBody f.nIn (s.splitFn planes f.nIn d).body && sameBut base true h (s.splitFn planes f.nIn d) f.nIn s.digit (withBits s.digit s.lo 16 d)) (2 * s.size)
  | none => false

/-- The same in groups of eight, without a sign (c/neon.c): the high half lies four words on. -/
def eightAt (L i j : Nat) : Nat := 8 * (i / 8 * L + j) + i % 8 / 2
def Seek.eightFn (s : Seek) (L nIn e : Nat) : Fn :=
  ⟨nIn, (List.range L).map fun j => .cat [⟨.n (s.table.getD (eightAt L e j) 0), 32 * (e % 2), 32⟩, ⟨.n (s.table.getD (eightAt L e j + 4) 0), 32 * (e % 2), 32⟩], (List.range L).map fun j => .n (nIn + j)⟩
def Seek.eightOk (L : Nat) (f : Fn) (s : Seek) : Bool :=
  s.out + L ≤ f.outs.length && s.table.all (· < f.nIn) && 0 < s.size && s.size % 8 == 0 && s.table.length == L * s.size && s.wide ≤ 64 && s.digit < f.nIn && s.bias.isNone &&
  match flattenBytes (f.pick (List.range' s.out L)) with
  | some h => h.nIn == f.nIn && wfBody h.nIn h.body &&
    let base := SEnv.setAll .nil 0 f.nIn (nodesFrom 0 f.nIn)
    allBelow (fun d => wfBody f.nIn (s.eightFn L f.nIn (d / 2)).body && sameBut base true h (s.eightFn L f.nIn (d / 2)) f.nIn s.digit (withBits s.digit s.lo s.wide d)) (2 * s.size)
  | none => false

def splitLe (c d : Nat) : Bool := c == d || c != 200 && d != 200 && d != 0
def splitScans (planes : Nat) : Scans := ⟨planes, fun _ _ _ => 0, 0, 1, []⟩
def splitTest (planes : Nat) (l : List Seek) (f : Fn) : Option (List Lane × Fn) := if l.all (Seek.splitOk planes f) then some (l.map (Seek.lane (splitScans planes)), f) else none

end NistP.Small
