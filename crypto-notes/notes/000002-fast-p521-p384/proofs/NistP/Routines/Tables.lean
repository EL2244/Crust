import NistP.Cores.P521Ifma256.TablePlain
/-! # Table lookups whose indices share words (search; not trusted) -/
namespace NistP.Routines
open NistP.Cores.P521Ifma256 Isa Isa.Sym NistP.Word Std

/-- As `findTables`; only the bits count that change a limb in some trial, and a negation under a mask belongs to the lookup. -/
def findByTrial (g : Fn) (words : List Nat) : Except String (List Pattern × List Occ) := do
  let m := stmtMap g
  let chosen := HashSet.ofList <| g.body.flatMap fun
    | .op .mux _ a b => [a, b].filterMap fun | .n i => some i | _ => none
    | _ => []
  let mut looked : HashSet Nat := {}
  let mut roots : HashSet Nat := {}
  let mut k := g.nIn
  for s in g.body do
    let uses := s.atoms.filterMap fun | .n i => if looked.contains i then some i else none | _ => none
    match s with
    | .sel .. => looked := looked.insert k
    | .op .add .. | .op .sub .. | .app .. => if chosen.contains k && !uses.isEmpty then looked := looked.insert k else for i in uses do roots := roots.insert i
    | _ => if !uses.isEmpty then looked := looked.insert k
    k := k + s.width
  let mut pats : Array Pattern := #[]
  let mut occs : Array Occ := #[]
  for z in roots.toArray.qsort (· < ·) do
    let c := ((visit m (fun _ i => words.contains i) z).run {}).2
    let c := { c with ins := c.ins.qsort (· < ·) }
    if !c.ins.all words.contains then throw s!"node {z} depends on {c.ins}"
    let h := coneFn m c [.n z]
    let trial (t : Nat) : Array W := randomWords t h.nIn
    let bits := (bitsOfCone h).filter fun b => (List.range 16).any fun t => let x := trial t
      (runFlat h x)[0]! != (runFlat h (x.modify b.1 (· ^^^ (1 <<< b.2))))[0]!
    if bits.length > 9 then throw s!"node {z}: bits {bits}"
    let alts := (List.range (2 ^ bits.length)).map fun v =>
      Atom.c (runFlat h (setBits (Array.replicate h.nIn 0) bits v))[0]!
    let runs := runsOf bits
    let h' : Fn := ⟨h.nIn, [.cat (runs.map (·.slice)), .sel (.n h.nIn) alts], [.n (h.nIn + 1)]⟩
    occs := occs.push ⟨pats.size, c.ins.toList.map .n, c.order.toList⟩
    pats := pats.push ⟨h, h', [(runs, [0])]⟩
  pure (pats.toList, occs.toList)

/-- Choices among words by bits of the scalar, whose words are `words`: look-ups in two halves under masks, and masked moves. -/
def findChoices (g : Fn) (words : List Nat) (scalar : List Nat) : Except String (List Pattern × List Occ) := do
  let m := stmtMap g
  let ctl := dependsOnly g scalar
  let ws := HashSet.ofList words
  let leaf (i : Nat) : Bool := ws.contains i || match m[i]? with
    | some (.cat l) => l.any fun s => s.len > 1 && match s.src with | .n j => ws.contains j | _ => false
    | _ => false
  let isSel : Atom → Bool := fun | .n i => (match m[i]? with | some (.sel ..) => true | _ => false) | _ => false
  let half (i : Nat) : Bool := match m[i]? with | some (.op .mux _ a (.n b)) => isSel a && ctl.contains b | _ => false
  let stop (p i : Nat) : Bool := if ctl.contains i then leaf i else match m[p]!, m[i]? with
    | .op .mux .., some (.sel ..) | .sel .., some (.cat _) => false
    | _, _ => !half i
  let mut index : HashMap (Nat × List Stmt) Nat := {}
  let mut pats : Array Pattern := #[]
  let mut occs : Array Occ := #[]
  let mut z := g.nIn
  for s in g.body do
    if let .op .mux (.n a) _ _ := s then if ctl.contains a && !ctl.contains z && !half z then
      let c := ((visit m stop z).run {}).2
      let c := { c with ins := (c.ins.filter ctl.contains).qsort (· > ·) ++ c.ins.filter (!ctl.contains ·) }
      let h := coneFn m c [.n z]
      if !index.contains (h.nIn, h.body) then
        let d := (c.ins.filter ctl.contains).size
        let trial (t : Nat) : Array W := randomWords t h.nIn
        let bits := ((List.range d).flatMap fun i => (List.range 64).map (i, ·)).filter fun b => (List.range 16).any fun t => let x := trial t
          (runFlat h x)[0]! != (runFlat h (x.modify b.1 (· ^^^ (1 <<< b.2))))[0]!
        if bits.length > 6 then throw s!"node {z}: bits {bits}"
        let alts := (List.range (2 ^ bits.length)).map fun v => Atom.n ((trial 0).idxOf (runFlat h (setBits (trial 0) bits v))[0]!)
        let runs := runsOf bits
        let h' : Fn := if bits.isEmpty then ⟨h.nIn, [], alts⟩ else ⟨h.nIn, [.cat (runs.map (·.slice)), .sel (.n h.nIn) alts], [.n (h.nIn + 1)]⟩
        index := index.insert (h.nIn, h.body) pats.size
        pats := pats.push ⟨h, h', [(if bits.isEmpty then runsOf (bitsOfCone h) else runs, [0])]⟩
      occs := occs.push ⟨index[(h.nIn, h.body)]!, c.ins.toList.map .n, c.order.toList⟩
    z := z + s.width
  pure (pats.toList, occs.toList)

end NistP.Routines
