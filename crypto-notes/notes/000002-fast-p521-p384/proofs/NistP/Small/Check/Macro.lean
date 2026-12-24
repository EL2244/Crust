import NistP.Small.Check.Glue
/-!
# Runs of the machine as single calls (not trusted: Small/Macro.lean)

A call of run i has the arguments and results of D.run i; 100 + n is the run that reads n bytes of a digest.  What its results hold is found
by evaluating the expected tree of the program on what is known of the arguments.
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace Expect

def Dump.givenOf (D : Dump) (i : Nat) : List Given := if i < 100 then (D.run i).given else Dump.bytesGiven 0 0 (i - 100)
def Dump.wantOf (D : Dump) (i : Nat) : List Arg := if i < 100 then (D.run i).want else [.data 0 [0], .data 0 (List.range' 1 9)]
def treeOf {α δ : Type} (K : Consts) (i : Nat) (S : Sig α δ) : RTree δ :=
  if i < 100 then program S K i else .ret (fine S) [f S "status" [all S], f S "load" ((List.range (i - 100)).map (S.call "items" · [S.inp 0]))]
/-- The strings whose numbers run i refuses out of range, and what it then shows. -/
def refusable (i : Nat) : List Nat := if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else inRows i
def Dump.refusing (D : Dump) (i : Nat) : List Arg := if i = 3 then [.data 0 [0]] else (D.run i).want

/-- refuse: the string h is out of range; stops: the status of SCALARS is not zero. -/
inductive Mode where
  | full | skip | refuse (h : Nat) | stops
inductive Side where
  | bad (d : DT) | stops (status a b : DT) | bad8 (d : DT)
  deriving DecidableEq
def spoilt (i : Nat) (d : DT) : Side := if i = 21 ∨ i = 22 then .bad8 d else .bad d

abbrev Value := Poly ⊕ DT
def constPoly (n : Nat) : Poly := if n = 0 then [] else [(n, [])]
def items (d : DT) (first count : Nat) : List (Nat × DT) := (List.range count).map fun j => (8, .call "items" (first + j) (DT.list [d]))

section
variable (s : Net) (le : Nat → Nat → Bool) (base : Nat → Nat) (x : Nodes)

/-- The inputs of the program (a search). -/
def Given.find : Given → Option (Nat × Value)
  | .elem c pos h => (s.elem le c (pick x pos)).map (h, .inl ·)
  | .data k pos h => (s.data base k (pick x pos)).map (h, .inr ·)
  | .bytes pos h .. => match s.cover base (x pos) 0 8 with
    | [(_, .call _ _ (.cons d _))] => some (h, .inr d)
    | _ => none
  | .num .. => none

/-- A string of known bytes -/
def spelt (l : List Nat) : DT := .call "table" 0 (DT.list (l.map .num))
def DT.nums : DT → List Nat
  | .call _ _ a => DT.nums a | .cons (.num n) r => n :: DT.nums r | _ => []
def bytesOf : Nat → Nat → List Nat
  | _, 0 => []
  | w, n + 1 => w % 256 :: bytesOf (w / 256) n
/-- A known byte in front of the string e -/
def tagged (t : Nat) (e : DT) : DT := .call "table" 0 (DT.list [.num t, e])
def behind (t : Nat) (e : DT) (first count : Nat) : List (Nat × DT) := (List.range count).map fun j => (8, if first + j = 0 then .num t else .call "items" (first + j - 1) (DT.list [e]))
/-- With these, and the strings all of whose words are constants (a search) -/
def Given.finds (l : List Given) : List (Nat × Value) :=
  (l.filterMap fun
    | Given.bytes pos h 0 _ => match s.cover base (x pos) 0 16 with | [(_, .num t), (_, .call _ _ (.cons e _))] => some (h, .inr (tagged t e)) | _ => none
    | _ => none) ++
  l.filterMap (·.find s le base x) ++ (l.filterMap fun | Given.bytes _ h 0 _ => some h | _ => none).filterMap fun h =>
    ((l.filterMap fun | Given.bytes pos k _ n => if k = h then some (match x pos with | .c v => some (bytesOf v.toNat n) | _ => none) else none | _ => none).mapM id).map fun b : List (List Nat) => (h, .inr (spelt b.flatten))

def Given.has (l : List (Nat × Value)) : Given → Bool
  | .elem c pos h => (s.elem le c (pick x pos)).any fun q => l.lookup h = some (.inl q)
  | .data k pos h => (s.data base k (pick x pos)).any fun d => l.lookup h = some (.inr d)
  | .num c pos n => s.elem le c (pick x pos) == some (constPoly n)
  | .bytes pos h first count => match l.lookup h with
    | some (.inr d) => s.cover base (x pos) 0 (8 * count) == items d first count || (match x pos with
      | .c v => d == spelt (DT.nums d) && ((DT.nums d).drop first).take count == bytesOf v.toNat count
      | _ => false) || match d with
      | .call _ _ (.cons (.num t) (.cons e _)) => d == tagged t e && s.cover base (x pos) 0 (8 * count) == behind t e first count
      | _ => false
    | _ => false
end

def onInputs (A : Atoms) (l : List (Nat × Value)) : Sig (Option Poly) (Option DT × Option (Option Poly)) :=
  { lift A.sig with inp := fun h => match l.lookup h with
      | some (.inl q) => (getOf A.look q, some (some q))
      | some (.inr d) => (some d, none)
      | none => (none, none) }

def settled : Arg × Option DT × Option (Option Poly) → Option (Arg × Value)
  | (a@(.elem ..), _, some (some q)) => some (a, .inl q)
  | (.elem .., _) => none
  | (a, d, _) => d.map (a, .inr ·)

/-- Fields one after the other; a bit between two is what the word a holds there. -/
def adjoining (a : DT) (pos : Nat) : Nat → List (Arg × Value) → List (Nat × DT)
  | lo, (.bits p l len, .inr d) :: r =>
    if p = pos ∧ l = lo then (len, d) :: adjoining a pos (lo + len) r
    else if p = pos ∧ l = lo + 1 then (1, .call "ext" 0 (DT.list [a, .num lo, .num 1])) :: (len, d) :: adjoining a pos (lo + 1 + len) r else []
  | _, _ => []

def factsOf (base : Nat → Nat) (y : Nodes) : List (Arg × Value) → List Fact
  | [] => []
  | a :: r => (match a with
      | (.elem c pos, .inl q) => [.elem c (pick y pos) q]
      | (.data k pos, .inr d) => [.data k (if k = 0 then trim (pick y pos) else pick y pos) d]
      | (.bits pos 0 _, _) => [.fields (y pos) (adjoining (raw base (y pos)) pos 0 (a :: r))]
      | _ => []) ++ factsOf base y r

def needsOf (n : Needs (Option DT × Option (Option Poly))) : Option (Needs DT) := each (fun x => (each Prod.fst x.2).map (x.1, ·)) n

/-- New conditions, facts and side conditions; nothing if the arguments are not known. -/
def Net.callAt (s : Net) (A : Atoms) (D : Dump) (le : Nat → Nat → Bool) (base : Nat → Nat) (x y : Nodes) (i : Nat) (mode : Mode) (l : List (Nat × Value)) : Option (Needs DT × List Fact × List Side) := do
  guard ((D.givenOf i).all (·.has s le base x l) && l.all (·.1 < rawBase))
  match mode, treeOf D.consts i (onInputs A l) with
  | .full, .ret n v =>
    guard (v.length == (D.wantOf i).length)
    pure (← needsOf n, factsOf base y (← each settled ((D.wantOf i).zip v)), [])
  | .refuse h, _ =>
    let some (.inr d) := l.lookup h | none
    guard (h ∈ refusable i ∧ i ≠ 3)
    pure ([], factsOf base y ((D.run i).want.zip (.inr (.num 1) :: .replicate ((D.run i).want.length - 1) (.inr (.num 0)))), [spoilt i d])
  | .stops, .ret _ ((some st, _) :: _) =>
    let some (.inr a) := l.lookup 0 | none
    let some (.inr b) := l.lookup 1 | none
    guard (i = 3)
    pure ([], factsOf base y [(.data 0 [0], .inr st)], [.stops st a b])
  | _, _ => none

def Net.call (s : Net) (A : Atoms) (D : Dump) (le : Nat → Nat → Bool) (base : Nat → Nat) (x y : Nodes) (i : Nat) (mode : Mode) : Option (Needs DT × List Fact × List Side) :=
  s.callAt A D le base x y i mode (Given.finds s le base x (D.givenOf i))

section
variable {m : Type → Type} [Monad m] [Alternative m] (look : Atom → m Nat) (back : Nat → m Atom) (now : m Atoms)
  (D : Dump) (le : Nat → Nat → Bool) (means : Nat → List Lane) (runs : Nat → Option Nat) (mode : Nat → Mode) (base : Nat → Nat)

def withRuns : List Isa.Stmt → Nat → Net × List Side → m (Net × List Side)
  | [], _, s => pure s
  | a :: r, i, s => do
    let t ← s.1.stmt look back le means base i a
    let A ← now
    let u := match a with
      | .app g args k => (runs g).bind fun j => t.call A D le base (nodesOf args) (from' i k) j (mode j)
      | _ => none
    withRuns r (i + a.width) (match u with
      | some u => (u.2.1.foldl Net.add { t with needs := u.1 ++ t.needs }, u.2.2 ++ s.2)
      | none => (t, s.2))

def netRuns (given : List Given) (f : Isa.Fn) (want : List Arg) : m (Needs DT × List DT × List Side) := do
  let gs ← each (Given.fact look back) given
  let s ← withRuns look back now D le means runs mode base f.body f.nIn (gs.foldl Net.add ⟨.nil, []⟩, [])
  match each (s.1.arg le base (nodesOf f.outs)) want with
  | none => failure
  | some vs => pure (s.1.needs, ← each (asData look) vs, s.2)
end

/-- first: atoms to begin with (a search); sides: which side conditions may be left, given the results. -/
def runsCheck (first : Atoms) (D : Dump) (le : Nat → Nat → Bool) (means : Nat → List Lane) (runs : Nat → Option Nat) (mode : Nat → Mode) (given : List Given)
    (f : Isa.Fn) (want : List Arg) (sides : List DT → Side → Bool) (expected : Sig (Option Poly) (Option DT) → RTree (Option DT)) : Bool :=
  Isa.foundOk (fun _ => ((netRuns Atoms.enter Atoms.recall get D le means runs mode (rawBase + ·) given f want first).map (·.2)).getD {}) fun A =>
  Isa.wfBody f.nIn f.body && given.all (fun g => g.below f.nIn && g.input < rawBase) && A.ordered &&
    (netRuns A.look A.back (some A) D le means runs mode (rawBase + ·) given f want).any fun r => r.2.2.all (sides r.2.1) && fits noNeed [] (expected A.sig) (.ret r.1 r.2.1)

def Expect.refused {α δ : Type} (S : Sig α δ) (K : Consts) (a n : Nat) (π : List Bool) : RTree δ :=
  match lower (along true (api (lift (cap S)) K a n true) π) with
  | .ret N _ => .ret (fine S ++ N) (S.num 1 :: .replicate (outBytes K.size a) (S.num 0))
  | t => t

/-- The atoms of the model of the glue. -/
def Dump.modelAtoms (D : Dump) (a n : Nat) (π : List Bool) : Atoms :=
  let g := D.glueFn a n π
  let few (i : Nat) := (g.2 i).filter fun L => !["inverse", "mul", "reduce"].contains L.name
  let atoms (means : Nat → List Lane) := atomsOf fun look back =>
    net look back (· ≤ ·) means (rawBase + ·) (D.apiGiven n) g.1 (testsWant π.length ++ [.data 0 [π.length]])
  let A := atoms g.2
  if A.size = 0 then atoms few else A

/-- As apiOk, for functions in which runs says which calls are runs of the machine. -/
def Dump.pathOk (D : Dump) (a n : Nat) (given : List Given) (le : Nat → Nat → Bool) (means : Nat → List Lane) (runs : Nat → Option Nat) (π : List Bool) (fn : Isa.Fn) : Bool :=
    let K := D.consts
    let A := D.modelAtoms a n π
    let g := firstOf fn π.length
    let rest := restOf fn π.length
    let want := resultWant (outBytes K.size a)
    g.outs.all (·.lt (g.nIn + (g.body.map (·.width)).sum)) &&
    [Mode.full, .stops].any (fun m => runsCheck A D le means runs (fun i => if i = 3 then m else .full) given g (testsWant π.length)
      (fun vs s => (a == 3 || a == 4) && (vs.zip π).any fun v => v.2 && s == .stops v.1 (.inp 5) (.inp 6)) (expected · K false a n π)) &&
    [Mode.full, .skip].any (fun m => runsCheck A D le means runs (fun i => if i = 3 then m else .full) given rest want (fun _ _ => false) (expected · K true a n π)) &&
    (!opens K a π || (if a < 2 ∨ a = 5 then [0] else if a = 2 then [0, 1] else []).all fun h =>
      runsCheck A D le means runs (fun i => if i < 3 ∨ i = 12 then .refuse h else .full) given rest want (fun _ s => s == .bad (.inp h)) (Expect.refused · K a n π))

end NistP.Small
