import NistP.GoSmall.Check.Turns
import NistP.GoSmall.Check.Find
/-! # The loops of avx2_amd64.s (not trusted): descriptions, and the functions of their parts as calls of lanes -/
namespace NistP.GoSmall.Asm.Pairs
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- A part sets the four elements from `to` on, each by a function of some elements: those of the state, then v, x, n and m.  Input 0 is the count. -/
structure Half where
  to : Nat
  lanes : List (Nat × List Nat)
  deriving Repr, Inhabited

def Half.fn (H : Half) (planes state all : Nat) : Fn :=
  ⟨planes * all + 1, H.lanes.map fun l => .app l.1 (l.2.flatMap fun e => (List.range planes).map fun k => .n (planes * e + k + 1)) planes,
    (List.range (planes * state)).map fun j => .n ((if H.to ≤ j / planes ∧ j / planes < H.to + 4 then planes * (all - H.to) + j else j) + 1)⟩

def Half.fine (H : Half) (state all : Nat) : Bool := H.lanes.length == 4 && H.to + 4 ≤ state && state ≤ all && H.lanes.all (·.2.all (· < all))

def elems (planes b n : Nat) : List Place := (List.range (planes * n)).map fun j => .cell b (1032 * (j % planes) + j / planes)

/-- The loop of double or step, with the places in the code. -/
def loop (nD planes : Nat) (step : Bool) (entry ready : Nat) (parts : List Nat) (tail : Nat) : Loop :=
  let runs (n : Nat) := (List.range planes).map fun k => (1032 * k, n)
  let n := if step then 20 else 8
  let ptrs : List (Loc × Nat × W) := [(7, 0, 0), (8, 1, 0)] ++ if step then [(10, 2, 16), (11, 3, 8)] else []
  let fixed : List (Loc × Val) := [(rsp, .ptr nD 8), (rbp, .ptr nD 16)]
  { entry, ready, parts, tail, slots := 3, saved := 2, nArgs := if step then 4 else 2, free := [], count := if step then 3 else 1, cnt := 1
    windows := [{ arg := some 0, runs := runs (n + 4), written := true }, { arg := none, plus := 10320, runs := [(0, 272)], written := true }] ++
      if step then [{ arg := some 1, step := 1, back := 2, runs := runs 2, written := false }, { arg := some 2, step := 1, back := 1, runs := runs 2, written := false }] else []
    ptrs, fixed, inv := (6, .ptr (nD + 1) (.ofNat 64 (8 * n))) :: ptrs.map (fun e => (e.1, .ptr (nD + 1 + e.2.1) e.2.2)) ++ fixed
    start := elems planes (nD + 1) n, state := elems planes (nD + 1) n, final := elems planes (nD + 1) n
    cols := if step then elems planes (nD + 3) 2 ++ elems planes (nD + 4) 2 else [] }

def same (n : Nat) : Fn := ⟨n, [], (List.range n).map .n⟩
/-- The state, behind the count and the frame pointer. -/
def behind (n : Nat) : Fn := ⟨n + 2, [], (List.range' 2 n).map .n⟩

/-- Where the pieces begin, and their numbers of steps. -/
structure Found where
  entry : Nat
  ready : Nat
  parts : List Nat
  tail : Nat
  heads : List Nat
  first : Nat
  steps : List Nat
  again : Nat
  last : Nat
  deriving Repr, Inhabited

def Found.loop (x : Found) (p : Program) (planes : Nat) (step : Bool) : Loop := Pairs.loop p.data.length planes step x.entry x.ready x.parts x.tail

def find (p : Program) (label : String) (planes : Nat) (step : Bool) : Found :=
  let nD := p.data.length
  let entry := entryOf p label
  let code := (p.code.zipIdx.drop entry).takeWhile fun x => !(x.1.mn matches .s .ret)
  let ready := (code.findSome? fun | ({ mn := .s (.jcc .e), ops := [.label (.code i)], .. }, _) => some i | _ => none).getD 0
  let parts := code.filterMap fun | ({ mn := .s .xor, .. }, i) => some i | _ => none
  let tail := entry + code.length - (if step then 7 else 5)
  let L := Pairs.loop nD planes step entry ready parts tail
  let n (S : Seg) := stepsTo p (L.job nD S 0) S.exit
  ⟨entry, ready, parts, tail, (List.range 64).map fun m => n (L.head nD (0x1f80 + m)), n (L.first nD), (List.range parts.length).map fun i => n (L.part i), n (L.again nD), n (L.last nD)⟩

/-- All but the parts. -/
def Found.frame (x : Found) (p : Program) (label : String) (planes : Nat) (step : Bool) : Bool :=
  let L := x.loop p planes step
  p.labels.lookup label == some x.entry && L.fine p.data.length && L.headsOk p x.heads && L.same p (L.first p.data.length) x.first .nil (same L.state.length) &&
    L.againOk p 1032 x.again && L.lastOk p x.last (sameFn .nil 0 · (behind L.state.length))

/-- Function 0 on a and the complement of b. -/
def flips (k : Nat) : Fn :=
  ⟨2 * k, (List.range k).map (fun i => .op .xor (.n (k + i)) (.c (-1)) (.c 0)) ++ [.app 0 ((List.range k).map .n ++ (List.range k).map fun i => .n (2 * k + i)) k], (List.range k).map fun i => .n (3 * k + i)⟩

def sizes (step : Bool) : Nat × Nat := if step then (20, 24) else (8, 8)
def fnAt (t : List (Option Fn)) (i : Nat) : Fn := (t.getD i none).getD default
def table (t : List (Option Fn)) (H : Half) : Trie Fn := H.lanes.foldr (fun l s => s.set l.1 (fnAt t l.1)) .nil
def Found.part (x : Found) (p : Program) (planes : Nat) (step : Bool) (t : List (Option Fn)) (i : Nat) (H : Half) : Bool :=
  let L := x.loop p planes step
  H.fine (sizes step).1 (sizes step).2 && H.lanes.all (fun l => noAsserts (fnAt t l.1)) && L.same p (L.part i) (x.steps.getD i 0) (table t H) (H.fn planes (sizes step).1 (sizes step).2)

end NistP.GoSmall.Asm.Pairs
