/-
lean --run Closure.lean ALLOW MODULE...: the reductions and simulators in the claims must be programs. A constant is marked if a
definition that names it may have no algorithm (`marked`). ALLOW has five kinds of lines:
  type T...   types of programs: the definitions of these types under the theorems of Sylvanite/Solution are roots
  root D...   further roots
  game D...   definitions under these theorems that no root reaches: the exceptions to "type", and all that name a marked constant
  C D...      definitions below the roots that may name the marked constant C
  free C...   marked constants that any definition may name
Propositions, types and real numbers are no programs and are not judged; `walk` says which are followed. Entries that are not needed are refused.
-/
import Lean
open Lean Meta

/-- Chosen by reading: constants that have code but search, enumerate or read a law; definitions that decide, invert or weigh what their
caller hands them, other than verdicts and rules of games; and the function that a public key fixes. -/
def marks : List Name := [`Classical.choice, `Nat.find, `Nat.findGreatest, `Set.univ, `HasSum, `PMF.instFunLike,
  `Sylvanite.Words.bit, `Sylvanite.Leak.upTo, `Sylvanite.Final.QPrf.seekG, `Sylvanite.Final.QPrf.seekS, `Sylvanite.Quantum.proj,
  `Sylvanite.Suite.QPrf.fixd, `Sylvanite.Tok.decodeBy, `Sylvanite.fibre, `Sylvanite.Privacy.weighted,
  `Sylvanite.Suite.keyOf, `Sylvanite.Final.keyFn, `Sylvanite.Final.goodKey, `Sylvanite.Final.Scheme.fn, `Sylvanite.Final.Scheme.ClientSim.fn]

def ours (n : Name) : MetaM Bool := do
  let env ← getEnv
  return (env.getModuleIdxFor? n).any fun i => [`Sylvanite, `Standards].contains env.header.modules[i]!.module.getRoot

inductive Kind | proof | prop | type | real | data deriving BEq

def kind (n : Name) : StateRefT (NameMap Kind) MetaM Kind := do
  if let some k := (← get).get? n then return k
  let t := (← getConstInfo n).type
  let k ← if ← isProp t then pure .proof else forallTelescopeReducing t fun _ b => do
    let b ← whnfR b
    return if b.isProp then .prop else if b.isSort then .type else if [`Real, `NNReal, `ENNReal, `EReal].contains b.getAppFn.constName then .real else .data
  modify (·.insert n k)
  return k

/-- Besides `marks`: a real number defined here, such as a probability, and a constant of a library that Lean cannot compile, that takes
a finite type, or that makes a type finite. The last decides which uniform laws occur. -/
def marked (n : Name) : StateRefT (NameMap Kind) MetaM Bool := do
  if marks.contains n then return true
  let c ← getConstInfo n
  if c matches .thmInfo _ then return false
  if ← ours n then return c matches .defnInfo _ && !(← getEnv).isProjectionFn n && (← kind n) == .real
  let finite (t : Expr) := [`Fintype, `FinEnum].contains t.getAppFn.constName
  return isNoncomputable (← getEnv) n || finite c.type.getForallBody || (c.type.find? fun | .forallE _ t _ .instImplicit => finite t | _ => false).isSome

/-- The constants of the value outside proofs. -/
def used (v : Expr) : MetaM (Array Name) := do
  let v ← Meta.transform v (skipConstInApp := true) (pre := fun e => return if ← isProof e then .done (mkConst ``True.intro) else .continue)
  return v.getUsedConstants

/-- The pairs of a definition and a marked constant that it names. A program uses a proposition only through a marked decision or one
defined here, so the walk from the roots stops at propositions; the walk from the claims (`whole`) also follows types and constructors. -/
partial def walk (free : List String) (whole : Bool) (todo : List Name) (seen : NameSet) (out : Array (Name × Name)) :
    StateRefT (NameMap Kind) MetaM (NameSet × Array (Name × Name)) := do
  let n :: todo := todo | return (seen, out)
  if seen.contains n || !(← ours n) then return ← walk free whole todo seen out
  let c ← getConstInfo n
  let k ← kind n
  if k == .proof && !c matches .ctorInfo _ || k == .prop && !whole then return ← walk free whole todo (if whole then seen.insert n else seen) out
  let around := if !whole then [] else c.type.getUsedConstants.toList ++ if let .inductInfo i := c then i.ctors else []
  let some v := c.value? (allowOpaque := true) | walk free whole (around ++ todo) (seen.insert n) out
  let some here ← if k == .data then some <$> v.getUsedConstants.filterM marked else pure none
    | walk free whole (around ++ v.getUsedConstants.toList ++ todo) (seen.insert n) out
  -- Removing the proofs is slow, and only matters here.
  let cs ← if here.all (free.contains ·.toString) then pure v.getUsedConstants else used v
  let here := here.filter cs.contains
  walk free whole (around ++ cs.toList ++ todo) (seen.insert n) (out ++ here.map (privateToUserName n, ·))

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let allow :: args := args | return 2
  let lines := (← IO.FS.lines allow).toList.map (fun l => (l.splitOn "#").head!.trimAscii.toString) |>.filter (· != "")
  let all := lines.flatMap fun l => (l.splitOn " ").tail.map fun n => ((l.splitOn " ").head!, n)
  let under (key : String) := (all.filter (·.1 == key)).map (·.2)
  let free := under "free"
  let full (key : String) := (under key).map fun n => if n == "PMF" then `PMF else ("Sylvanite." ++ n).toName
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {}
  let claims := (env.header.moduleNames.zip env.header.moduleData).toList.flatMap fun (m, d) =>
    if (`Sylvanite.Solution).isPrefixOf m then d.constants.toList.flatMap fun c => if c matches .thmInfo _ then c.type.getUsedConstants.toList else [] else []
  let go : StateRefT (NameMap Kind) MetaM (List Name × Array (Name × Name) × Array (Name × Name) × Array (Name × Name) × List Name × List Name) := do
    let (reached, rest) ← walk free true claims {} #[]
    let typed : List (Name × Name) ← reached.toList.filterMapM fun n => do
      let .defnInfo d ← getConstInfo n | return none
      let t ← forallTelescopeReducing d.type fun _ b => pure b.getAppFn.constName
      return if (full "type").contains t then some (n, t) else none
    let roots := full "root" ++ (typed.map (·.1)).filter fun n => !(full "game").contains (privateToUserName n)
    let (programs, below) ← walk free false roots {} #[]
    let programs := programs.toList.foldl (fun s n => s.insert (privateToUserName n)) ({} : NameSet)
    let apart := (rest ++ typed.toArray.map (Prod.map privateToUserName id)).filter (!programs.contains ·.1)
    return (roots, below, rest, apart, typed.map (·.2), (full "root").filter fun n => claims.isEmpty || reached.contains n && !typed.any (·.1 == n))
  let ((roots, below, rest, apart, types, needed), _) ← (go.run' {}).run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  let short (n : Name) := (n.replacePrefix `Sylvanite .anonymous).toString
  let sorted (a : Array String) := (a.qsort (· < ·)).toList.eraseDups
  let shown (a : Array (Name × Name)) := a.filter (!free.contains ·.2.toString)
  let found := sorted ((shown below).map fun (n, m) => s!"{m} {short n}") ++ sorted ((shown apart).map fun (n, _) => s!"game {short n}") ++
    sorted (types.toArray.map (s!"type {short ·}")) ++ needed.map (s!"root {short ·}") ++
    (free.filter fun f => (below ++ rest).any (·.2.toString == f)).map ("free " ++ ·)
  let why (l : String) := " ".intercalate (sorted ((shown apart).filterMap fun (n, m) => if l == s!"game {short n}" then some m.toString else none))
  let listed := all.map fun (m, n) => s!"{m} {n}"
  let bad := (found.filter (!listed.contains ·)).map (fun l => s!"not allowed: {l} {why l}") ++ (listed.filter (!found.contains ·)).map (s!"not needed: {·}")
  bad.forM IO.eprintln
  IO.println s!"closure: {roots.length} roots, {found.length} entries"
  return if bad.isEmpty && !roots.isEmpty then 0 else 1
