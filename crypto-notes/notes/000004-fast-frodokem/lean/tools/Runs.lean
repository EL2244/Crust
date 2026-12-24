import Lean
/-!
Fails unless each claim GROUP.NAME of Challenge.lean has a theorem FrodoAsm.Witness.Runs.GROUP.NAME,
which applies it where its hypotheses hold.

* its statement is about runs of the machine, the code and the Verus contract of the claim, or about
  the function that the claim equates to a Verus function, and is not a claim restated;
* where the claim is X_correct, X_safe, X_contract or stack_held, it is X_runs, X_quiet, X_called or
  stack_kept of the same arguments;
* each condition X_counts under it has its instances, X_in_use;
* its proof rests on the theorem of Solution.lean of that name, for _STACK also on that of _SAFE,
  and on no other result on a routine.
It finds slips, not disguises. Run by check.sh.
-/
open Lean

/-- The constants that `e` names, itself or through those that `inside` accepts. -/
partial def reached (env : Environment) (inside : Name → Bool) (e : Expr) : Array Name := Id.run do
  let mut todo := e.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if inside n then todo := todo ++ (env.find? n).get!.getUsedConstantsAsSet.toArray
  return seen.toArray

def forms :=
  [("_correct", "_runs"), ("_safe", "_quiet"), ("_contract", "_called"), ("stack_held", "stack_kept")]

/-- What is wrong with the run of a claim. -/
def faults (env : Environment) (claim : Name) (ci : ConstantInfo) : List String := Id.run do
  let some (.thmInfo v) := env.find? (claim.replacePrefix `FrodoAsm.Challenge `FrodoAsm.Witness.Runs)
    | return ["no theorem"]
  let module (n : Name) : Name :=
    (env.getModuleIdxFor? n).elim .anonymous fun i => env.header.moduleNames[i.toNat]!
  let root (n : Name) := (module n).getRoot
  let group := claim.getPrefix.getString!
  let body := ci.value!
  let head := body.getAppFn.constName?.filter (root · == `Spec)
  let result (n : Name) := module n == `Solution ||
    (module n).components.any ([`Routines, `Decoded].contains ·)
  let says := reached env (root · == `Witness) v.type
  let uses := (reached env (fun n => [`Witness, `Proof].contains (root n) && !result n)
    v.value).filter result
  let code (ns : Array Name) := (ns.filter (·.toString.endsWith "_mc")).qsort Name.lt
  let about := if group == "Verus" then #[body.getForallBody.appArg!.getAppFn.constName!] else
    (reached env (head == some ·) body).filter (module · == `Gen.Verus) ++
      #[`Isa.runM, `FrodoAsm.Witness.Caller ++ group.toLower.toName]
  let restated := says.any fun n => [`FrodoAsm.call, `FrodoAsm.meets, `FrodoAsm.frame_held].contains n ||
    root n == `Challenge || forms.any (n.toString.endsWith ·.1)
  let form := head.map fun n => forms.foldl (fun s f => s.replace f.1 f.2) n.getString!
  let instances (n : Name) := root n != `Witness || !n.toString.endsWith "_counts" ||
    match env.find? (n.toString.replace "_counts" "_in_use").toName with
    | some (.thmInfo w) => w.type.getUsedConstants.contains n
    | _ => false
  let mut found := []
  unless about.all says.contains && code says == code body.getUsedConstants && !restated do
    found := "not a run of the code of the claim" :: found
  unless head.isNone || v.type.getAppFn.constName?.map (·.getString!) == form &&
      v.type.getAppArgs == body.getAppArgs do
    found := "not the form of the claim" :: found
  unless says.all instances do found := "a condition on counts has no instances" :: found
  let own := claim.replacePrefix `FrodoAsm.Challenge `FrodoAsm.Solution
  let safe := (own.toString.replace "_STACK" "_SAFE").toName
  unless uses.qsort Name.lt == #[safe, own].eraseReps do
    found := s!"rests on {uses}" :: found
  return found

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `All}] {}
  let mut count := 0
  let mut status : UInt32 := 0
  for (claim, ci) in env.constants.map₁.toList do
    unless (`FrodoAsm.Challenge).isPrefixOf claim && ci.isDefinition && ci.type.isProp do continue
    count := count + 1
    for fault in faults env claim ci do
      IO.eprintln s!"the run of {claim}: {fault}"
      status := 1
  IO.println s!"{count} claims"
  return if count == 0 then 1 else status
