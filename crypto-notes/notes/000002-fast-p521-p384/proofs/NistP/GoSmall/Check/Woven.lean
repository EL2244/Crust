import NistP.GoSmall.Check.Find
/-! # Lookups in woven tables: what is checked.  Nothing here is trusted: GoSmall/Asm/Woven.lean has the proofs. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- scanPairs(w, d, n, t, digits, negate), on a half table of g groups. -/
def wovenCall (nD entry d n planes g y : Nat) : Contract :=
  leaf false nD entry [.buf ((List.range planes).map fun k => (k * 1032 + d, 4)) true, .word d, .word n, .buf [(0, 4 * planes * g)] false, .word (4 * planes * g), .unused,
    .buf [(0, 2)] false, .unused, .unused, .word y]

/-- From the 4g words of a plane: the word of entry d / 2, with both halves negated if y and d are odd. -/
def wovenWord (g y d : Nat) : Fn :=
  let (n, w) := (4 * g + 1, 4 * (d / 2 / 4) + d / 2 % 4 / 2)
  let join := Stmt.cat [⟨.n w, 32 * (d / 2 % 2), 32⟩, ⟨.n (w + 2), 32 * (d / 2 % 2), 32⟩]
  if y = 1 ∧ d % 2 = 1 then
    ⟨n, [join, .op .xor (.n n) (.c (-1)) (.c 0), .cat [⟨.n (n + 1), 0, 32⟩], .op .sub (.n (n + 2)) (.c 0xffffffff) (.c 0),
      .cat [⟨.n (n + 1), 32, 32⟩], .op .sub (.n (n + 4)) (.c 0xffffffff) (.c 0), .cat [⟨.n (n + 3), 0, 32⟩, ⟨.n (n + 5), 0, 32⟩]], [.n (n + 6)]⟩
  else ⟨n, [join], [.n n]⟩

/-- h gives it for digit j, whatever the top bit of the digit is. -/
def wovenOk (g y j : Nat) (h : Fn) : Bool := (flattenBytes h).any fun h =>
  h.nIn == 4 * g + 1 && allBelow (fun d => sameAt true .nil 0 h (wovenWord g y d) [] [] h.nIn (fixBits [⟨4 * g, 16 * j, 15⟩] d (idArgs h.nIn))) (8 * g)

def plane (planes g k : Nat) : List Nat := (List.range (4 * g)).map (fun i => 4 * planes + 4 * (i / 4 * planes + k) + i % 4) ++ [4 * planes * (g + 1)]
/-- Calls with one result each. -/
def fan (nIn : Nat) (calls : List (Nat × List Nat)) (outs : List Atom) : Fn := ⟨nIn, calls.map fun c => .app c.1 (c.2.map .n) 1, outs⟩
def wovenAll (planes g n : Nat) : Fn :=
  let nIn := 4 * planes * (g + 1) + 2
  fan nIn ((List.range (4 * planes)).map fun i => (i % 4, plane planes g (i / 4))) ((List.range (4 * planes)).map fun i => .n (if i % 4 < n then nIn + i else i))

def tableOf (hs : List Fn) : Trie Fn := hs.zipIdx.foldr (fun e t => t.set e.2 e.1) .nil
def wovenRun (p : Program) (e planes g y : Nat) (hs : List Fn) (n : Nat) (S : Split) : Bool :=
  S.w == 1 && S.offs == [(2, 0)] && (split p S (wovenCall p.data.length e 0 n planes g y)).any fun f => sameFn (tableOf hs) 8 f (wovenAll planes g n)
def wovenRuns (p : Program) (label : String) (planes g y : Nat) (hs : List Fn) (n : Nat) (S : Split) : Bool :=
  hs.all noAsserts && (p.labels.lookup label).any fun e => wovenRun p e planes g y hs (n + 1) S

/-! Searches -/
def wovenSplit (p : Program) (label : String) (planes g y n : Nat) : Split :=
  let c := wovenCall p.data.length (entryOf p label) 0 n planes g y
  let S := Split.find p c 1 [(2, 0)]
  let S := { S with mid := S.mid + 1, head := S.head + 1 }
  { S with tail := stepsOf p (S.rest p.data.length c ((check p (S.job p.data.length c S.head)).getD default).1.post) }
def wovenLanes (p : Program) (label : String) (planes g y : Nat) : List Fn :=
  let f := (split p (wovenSplit p label planes g y 4) (wovenCall p.data.length (entryOf p label) 0 4 planes g y)).getD default
  (List.range 4).map fun j => ((normAt false .nil 0 (f.pick [j]) (4 * g + 1) ((List.range f.nIn).map fun i =>
    (((plane planes g 0).idxOf? i).map fun k => [⟨.n k, 0, 64⟩]).getD []))).getD default

end NistP.GoSmall.Asm
