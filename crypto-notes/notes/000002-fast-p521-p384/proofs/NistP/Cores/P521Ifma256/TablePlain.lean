import NistP.Cores.P521Ifma256.Plain
/-!
# Table lookups in constant tables as plain selections (search; not trusted)

A limb of a looked-up table entry is a function of a few bits of the words `words`; its plain form selects among constants.
-/
namespace NistP.Cores.P521Ifma256
open Isa Isa.Sym NistP.Word Std

/-- The bits of inputs that matter in a cone: all that slices read, but of the operand of a sign extension the top bit alone. -/
def bitsOfCone (h : Fn) : List (Nat × Nat) := Id.run do
  let mut signs : HashSet Nat := {}
  for s in h.body do
    if let .op .sar (.n i) (.c 63) _ := s then signs := signs.insert i
  let mut r : HashSet (Nat × Nat) := {}
  let mut k := h.nIn
  for s in h.body do
    if let .cat l := s then
      let mut pos := 0
      for x in l do
        if let .n i := x.src then
          if i < h.nIn then
            for j in [0:x.len] do
              if !signs.contains k || pos + j = 63 then r := r.insert (i, x.lo + j)
        pos := pos + x.len
    k := k + 1
  return (r.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).toList

def findTables (g : Fn) (words : List Nat) : Except String (List Pattern × List Occ) := do
  let m := stmtMap g
  let mut looked : HashSet Nat := {}
  let mut roots : HashSet Nat := {}
  let mut k := g.nIn
  for s in g.body do
    let uses := s.atoms.filterMap fun | .n i => if looked.contains i then some i else none | _ => none
    match s with
    | .sel .. => looked := looked.insert k
    | .op .add .. | .op .sub .. | .app .. => for i in uses do roots := roots.insert i
    | _ => if !uses.isEmpty then looked := looked.insert k
    k := k + s.width
  let mut pats : Array Pattern := #[]
  let mut occs : Array Occ := #[]
  for z in roots.toArray.qsort (· < ·) do
    let c := ((visit m (fun _ i => words.contains i) z).run {}).2
    let c := { c with ins := c.ins.qsort (· < ·) }
    if !c.ins.all words.contains then throw s!"node {z} depends on {c.ins}"
    let h := coneFn m c [.n z]
    let bits := bitsOfCone h
    if bits.length > 9 then throw s!"node {z}: bits {bits}"
    let alts := (List.range (2 ^ bits.length)).map fun v =>
      Atom.c (runFlat h (setBits (Array.replicate h.nIn 0) bits v))[0]!
    let runs := runsOf bits
    let h' : Fn := ⟨h.nIn, [.cat (runs.map (·.slice)), .sel (.n h.nIn) alts], [.n (h.nIn + 1)]⟩
    occs := occs.push ⟨pats.size, c.ins.toList.map .n, c.order.toList⟩
    pats := pats.push ⟨h, h', [(runs, [0])]⟩
  pure (pats.toList, occs.toList)

end NistP.Cores.P521Ifma256
