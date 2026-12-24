import NistP.Small.Check.Routine
import NistP.Small.Check.ReturnA64
import NistP.Small.Check.ExtraBounds
import Isa.RelocFind
import Isa.A64.Layer
/-! # BASE and TIMES on AArch64: routines as units of the machine -/
namespace NistP.Small.A64.Routed
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64
open NistP.Small.X86 (Routine Parts)

/-- A routine may change what a call need not keep: x0 to x17, x30, the flags, the vector registers, and the predicates named. -/
def keptBut (ps : List Nat) : List Loc := (List.range Loc.count).filter fun l => !(xLoc 0 :: xLoc 30 :: [nLoc, zLoc, cLoc, vLoc] ++ scratch (aapcs 0) false ++ ps.map (Loc.v · 4)).contains l
variable (r : Routine)
def sig (p : Program) : Sig :=
  { entry := (p.labels.lookup r.name).getD 0, args := ([(3 * r.w, true), (r.w, false)] ++ if r.point then [(3 * r.w, false)] else []).map fun a => ⟨8 * a.1, a.2⟩, stack := r.used
    «alias» := false, clears := false, kept := r.kept }
def use (p : Program) : Sym.Use := ⟨0, contract (sig r p) p.data.length false, r.w * r.ins, 3 * r.w⟩

def number (F : Field) : Nat := ["384", "521", "384s", "521s", "", "", "384w"].idxOf F.name
def next (p : Program) : Nat := (p.labels.lookup "Lm_next").getD 0

/-- The handler for the instruction w, with the word CHOICE.  Inputs: ok, the scalar (ten words), the coordinates of the point. -/
def job (p : Program) (F : Field) (choice w : Nat) (left : List Place := []) : Job :=
  let (nD, i, top) := (p.data.length, decode w, (r.stack / 4080 + 1) * 4080)
  let at' (l k : Nat) : Place × Val := (.reg (xLoc l), .ptr (nD + 1) (.ofNat 64 (8 * k)))
  let c (l k : Nat) : Place × Val := (.reg (xLoc l), .c (.ofNat 64 k))
  let point := if r.point then List.range 3 else []
  { entry := (p.labels.lookup "Lm_routine").getD 0
    regions := List.filter (fun z => z.lo < z.hi) <| [⟨nD, 0, top + 8, true⟩, ⟨nD, top + 376, top + 400, false⟩, ⟨nD + 3, 0, if r.point then 0 else 1024 * (choice / 2 ^ 56), false⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 80, false⟩, ⟨nD + 1, 1352, 1360, false⟩,
      ⟨nD + 1, 8 * scratchAt, 8 * (scratchAt + 64), true⟩, ⟨nD + 2, 0, 8, false⟩] ++
      point.map (fun j => ⟨nD + 1, 8 * i.b + 80 * j, 8 * i.b + 80 * j + 72, false⟩) ++ (List.range 3).map fun j => ⟨nD + 1, 8 * i.d + 80 * j, 8 * i.d + 80 * j + 72, true⟩
    aligns := [(nD, 16, 0)]
    pre := [(.reg spLoc, .ptr nD (.ofNat 64 top)), (.reg (xLoc 29), .ptr nD (.ofNat 64 (top + frame p))), at' 28 0, at' 1 i.a, at' 2 i.b, c 3 i.n, c 5 i.code, (.reg (xLoc 27), .ptr (nD + 2) 8),
      (.cell (nD + 2) 0, .c (.ofNat 64 w)), (.cell (nD + 1) 169, .c (.ofNat 64 choice)), (.cell nD (top / 8 + 47), .c (.ofNat 64 (number F))), (.cell nD (top / 8 + 48), .inp 0)] ++
      (if r.point ∨ choice < 2 ^ 56 then [] else (.cell nD (top / 8 + 49), .ptr (nD + 3) 0) :: (List.range (choice / 2 ^ 56 * 16)).map fun k => (.cell (nD + 3) (8 * k), .inp (r.nArg + k))) ++      -- the text that BASE loads
      (List.range 10).map (fun k => (.cell (nD + 1) (i.a + k), .inp (1 + k))) ++ point.flatMap fun j => (List.range 9).map fun k => (.cell (nD + 1) (i.b + 10 * j + k), .inp (11 + 9 * j + k))
    nArg := r.nArg, pub := [], outs := (List.range 27).map (fun k => .cell (nD + 1) (i.d + 10 * (k / 9) + k % 9)) ++ left, steps := 0, uses := [use r p] }

/-- With the cells that are named as further results: none, or all that the handler leaves in the scratch -/
def handlerOk (p : Program) (F : Field) (choice : Nat) (l : Parts) (c : Nat × List Place × Contract) : Bool :=
  Inv.along p (job r p F choice c.1 c.2.1) [] (some (next p)) (us := [use r p]) fun x =>
    x.1 == c.2.2 && noAssert x.2.body && x.2.nIn == r.nArg && 27 ≤ x.2.outs.length && sameFn l.trie 2 (x.2.pick (List.range 27)) r.fn
/-- The contracts for the instructions in these programs (a search) -/
def handlers (p : Program) (F : Field) (choice : Nat) (l : List (List Nat)) : List (Nat × List Place × Contract) :=
  ((l.flatMap fun g => (X86.decodeWords g).filter (· % 256 == if r.point then 32 else 31)).eraseDups).map fun w =>
    let c := Inv.common p (job r p F choice w) [[]] (some (next p)) [use r p]
    let left := c.post.filterMap fun | (.cell b k, .any) => if b = p.data.length + 1 then some (.cell b k) else none | _ => none
    (w, left, Inv.common p (job r p F choice w left) [[]] (some (next p)) [use r p])

/-- CHECK against a bound that is no constant.  Inputs: ok, the number, the bound. -/
def boundJob (p : Program) (w : Nat) : Job :=
  let (nD, i) := (p.data.length, decode w)
  { entry := (p.labels.lookup "Lm_CHECK").getD 0, regions := [⟨nD, 384, 392, false⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 72, false⟩, ⟨nD + 1, 8 * i.b, 8 * i.b + 72, false⟩], aligns := [(nD, 16, 0)]
    pre := [(.reg spLoc, .ptr nD 0), (.reg (xLoc 1), .ptr (nD + 1) (.ofNat 64 (8 * i.a))), (.reg (xLoc 2), .ptr (nD + 1) (.ofNat 64 (8 * i.b))), (.cell nD 48, .inp 0)] ++
      (List.range 9).flatMap fun k => [(.cell (nD + 1) (i.a + k), .inp (1 + k)), (.cell (nD + 1) (i.b + k), .inp (10 + k))]
    nArg := 19, pub := [], outs := [.reg (xLoc 0)], steps := 0, uses := [] }
def boundRef : Fn :=
  ⟨19, (List.range 9).map (fun i => .op (.borrow 64) (.n (1 + i)) (.n (10 + i)) (if i = 0 then .c 0 else .n (18 + i))) ++
    (List.range 8).map (fun i => .op .or (.n (if i = 0 then 1 else 27 + i)) (.n (2 + i)) (.c 0)) ++
    [.op .eqz (.n 35) (.c 0) (.c 0), .op .mux (.n 27) (.n 36) (.c 1), .op .ltu (.n 37) (.c 1) (.c 0), .op .mux (.n 38) (.n 0) (.c 0)], [.n 39]⟩
def boundOk (p : Program) (c : Nat × Contract) : Bool :=
  Inv.along p (boundJob p c.1) [] (p.labels.lookup "Lm_check_st") fun x => x.1 == c.2 && noAssert x.2.body && x.2.nIn == 19 && sameFn .nil 0 x.2 boundRef
/-- Their contracts (a search) -/
def boundFound (p : Program) (l : List (List Nat)) : List (Nat × Contract) :=
  ((l.flatMap fun g => (X86.decodeWords g).filter fun w => w % 256 == 1 && 170 ≤ (decode w).b).eraseDups).map fun w => (w, Inv.common p (boundJob p w) [[]] (p.labels.lookup "Lm_check_st"))
def boundReady (c : Nat × Contract) : Ready := ⟨c.2, 19, 1, [boundLane true]⟩

/-- The units that the runs need; the clearing reads the word CHOICE (a search). -/
def findUnits (p : Program) (U : Setup) (rs : List Ready) (l : List Run) : Except String Units := do
  let (nD, label) := (p.data.length, fun n => (p.labels.lookup ("Lm_" ++ n)).getD 0)
  let known ← l.foldlM (init := #[]) fun known r => (·.2) <$>
    let g := call p U.F r
    discover p (bases.length + rs.length) (g.job (aapcs 0) nD 0 []) (.inp g.nArg) (fun i S u => if i != label "status_end" + 1 then rule p U.F g (bases.length + rs.length) i S u else some do
      let like := { hints nD S [] [xLoc 0, nLoc, zLoc, cLoc, vLoc] ((List.range 96).map (g.stack / 8 - ·)) [169] with aligns := [(nD, 16, 0), (nD + 2, 64, 0)] }
      pure [(← infer p { entry := i, stop := .at (label "return"), outs := some [], like := some like, keepOnly := false }, [], .nothing)]) known
      (rs.zipIdx.map fun r => ⟨bases.length + r.2, r.1.c, r.1.nArg, r.1.nOut⟩)
  pure (known.toList.map fun u => (u.1, u.2.1, u.2.2.1))

/-- Below the stack of each routine that a run on secrets calls, END clears 16 KiB more (part of the statements). -/
def roomy (b t : Routine) (g : Run) : Bool := !g.secret || (X86.decodeWords g.prog).all fun w => (w % 256 != 31 || b.used + 16384 ≤ deep g) && (w % 256 != 32 || t.used + 16384 ≤ deep g)

/-- REDUCE modulo p is an instruction of these programs. -/
def reducing (U : Setup) : Setup := { U with lanes := fun s => if s = "reduceP" then one "reduce" [.const U.F.p, .data 0 (nine 0)] 9 else U.lanes s }

/-- The routine's program q lies in p, and its contract there says at least what the use u says. -/
def linked (q p : Program) (g : Sig) (top : Nat) (at' : Reloc) (u : Sym.Use) : Bool :=
  let c := at'.contract (Isa.A64.contract g q.data.length false top)
  at'.ok q p && Isa.A64.onWords g && u.nArg == (g.places q.data.length false).length && u.f == 0 && c.coarser u.c.post && { c with post := u.c.post } == u.c
/-- Where it lies (a search by the labels that both have) -/
def placed (q p : Program) : Reloc := match findReloc { q with labels := (q.labels.map fun l => (if l.1.startsWith "Lm_" then l.1 else "Lm_" ++ if l.1.startsWith "L" then (l.1.drop 1).toString else l.1, l.2)).filter fun l => (p.labels.lookup l.1).isSome && !l.1.endsWith "_end" } p with | .ok r => r | .error e => panic! e

end NistP.Small.A64.Routed
