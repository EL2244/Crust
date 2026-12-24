import Lean
/-! The far modules are those that the real build has: NistP, Compose, and Transfer but for Transfer.Arm, Transfer.X86 and the samples that name an image.
join uses MODULE.. : the constants of far modules that the other declarations of Transfer.*, SailArm.* and SailX86.* below these modules name, each with its module and a hash.
join check FILE : the same lines for the names in FILE, with the axioms of each.
join axioms LIST : for each theorem of the list (module, namespace, names) the axioms of it and those before it, not looking into the constants of far modules.
The hash covers a theorem's statement, or a definition's type and value, through all definitions of far modules and Isa; proofs inside are replaced by their statements. -/
open Lean
abbrev H := UInt64 × UInt64
def mix (a b : H) : H := (mixHash a.1 b.1, (a.2 * (0x9E3779B97F4A7C15 : UInt64) + (b.2 ^^^ (b.2 >>> 29))) * (0xBF58476D1CE4E5B9 : UInt64) + (a.2 >>> 31))
def str (s : String) : H := s.toUTF8.foldl (fun h b => mix h (b.toUInt64, b.toUInt64 + 1)) (7, 11)
structure S where
  e : Std.HashMap USize H := {}
  c : Std.HashMap Name H := {}
  keep : Array Expr := #[]
abbrev M := StateRefT S IO
/-- Constants, and the modules in which they lie -/
structure Env where
  find? : Name → Option ConstantInfo
  mod : Name → Name
def Env.of (env : Environment) : Env := ⟨(env.find? ·), fun n => ((env.getModuleIdxFor? n).map fun i => env.header.modules[i.toNat]!.module).getD .anonymous⟩
def far (m : Name) : Bool := [`NistP, `Compose].contains m.getRoot || m.getRoot == `Transfer && !(`Transfer.Arm).isPrefixOf m && !(`Transfer.X86).isPrefixOf m && !m.toString.startsWith "Transfer.Claims.X86Sample"
def ours (env : Env) (n : Name) : Bool := far (env.mod n) || (env.mod n).getRoot == `Isa
partial def level (ps : List Name) : Level → H
  | .zero => (1, 1) | .succ a => mix (2, 2) (level ps a) | .max a b => mix (3, 3) (mix (level ps a) (level ps b)) | .imax a b => mix (4, 4) (mix (level ps a) (level ps b))
  | .param n => str (toString n) | .mvar _ => (6, 6)
mutual
unsafe def expr (env : Env) (e : Expr) : M H := do
  let k := ptrAddrUnsafe e
  if let some h := (← get).e[k]? then return h
  let h ← match e with
    | .bvar i => pure (mix (10, 10) (i.toUInt64, i.toUInt64))
    | .sort l => pure (mix (11, 11) (level [] l))
    | .const n ls => return ls.foldl (fun h l => mix h (level [] l)) (mix (12, 12) (← const env n))
    | .app a b => pure (mix (13, 13) (mix (← expr env a) (← expr env b)))
    | .lam _ t b _ => pure (mix (14, 14) (mix (← expr env t) (← expr env b)))
    | .forallE _ t b _ => pure (mix (15, 15) (mix (← expr env t) (← expr env b)))
    | .letE _ t v b _ => pure (mix (16, 16) (mix (← expr env t) (mix (← expr env v) (← expr env b))))
    | .lit (.natVal n) => pure (mix (17, 17) (str (toString n)))
    | .lit (.strVal s) => pure (mix (18, 18) (str s))
    | .mdata _ a => expr env a
    | .proj s i a => pure (mix (19, 19) (mix (str (toString s)) (mix (i.toUInt64, i.toUInt64) (← expr env a))))
    | _ => throw (IO.userError "free variable")
  modify fun s => { s with e := s.e.insert k h, keep := s.keep.push e }
  return h
unsafe def const (env : Env) (n : Name) : M H := do
  if let some h := (← get).c[n]? then return h
  let name := str (toString n)
  unless ours env n do return name
  let some i := env.find? n | throw (IO.userError s!"no {n}")
  let ps := i.levelParams.foldl (fun h p => mix h (str (toString p))) (0, 0)
  let h ← match i with
    | .thmInfo t => pure (mix (20, 20) (← expr env t.type))
    | .defnInfo d => do
      if d.safety != .safe then pure name else pure (mix (21, 21) (mix (← expr env d.type) (← expr env d.value)))
    | .inductInfo d => do
      for m in d.all do modify fun s => { s with c := s.c.insert m (str (toString m)) }
      let mut h := name
      for m in d.all do
        let some (.inductInfo x) := env.find? m | continue
        h := mix (mix h (x.numParams.toUInt64, x.numIndices.toUInt64)) (← expr env x.type)
        for c in x.ctors do h := mix (mix h (str (toString c))) (← expr env (env.find? c).get!.type)
      modify fun s => { s with e := {} }
      for m in d.all do modify fun s => { s with c := s.c.insert m (mix (str (toString m)) (mix ps h)) }
      return (← get).c[n]!
    | .ctorInfo c => pure (mix name (← const env c.induct))
    | .recInfo r => pure (mix name (← const env r.getMajorInduct))
    | .axiomInfo a => pure (mix (20, 20) (← expr env a.type))
    | _ => pure (mix name (← expr env i.type))
  let h := mix ps h
  modify fun s => { s with c := s.c.insert n h }
  return h
end
/-- The axioms that Lean wrote into the compiled module, which `#print axioms` reads -/
unsafe def recorded (d : ModuleData) (n : Name) : Array Name :=
  ((d.entries.find? (privateToUserName ·.1 == `Lean.exportedAxiomsExt)).bind fun e => (unsafeCast e.2 : Array (Name × Array Name)).find? (·.1 == n)).elim #[`unknown] (·.2)
/-- The far modules and Isa below these, without the constants of shares (names in x and a number), which hold proofs only: one that is missed changes a hash. -/
unsafe def read (mods : List Name) : IO (Env × (Name → Array Name)) := do
  let mut todo := mods; let mut seen : NameSet := {}; let mut all : Std.HashMap Name (ConstantInfo × Name × ModuleData) := {}
  while true do
    let m :: t := todo | break
    todo := t
    if seen.contains m || !(far m || m.getRoot == `Isa) then continue
    seen := seen.insert m
    let (d, _) ← readModuleData (← findOLean m)
    todo := d.imports.toList.map (·.module) ++ todo
    let s := m.toString.dropEndWhile Char.isDigit
    unless m.toString.back.isDigit && s.endsWith "x" && !["Avx", "Mulx", "Adx"].any (s.endsWith ·) && !(`NistP.Small.Dump).isPrefixOf m do
      for n in d.constNames, c in d.constants do all := all.insertIfNew n (c, m, d)
  return (⟨fun n => all[n]?.map (·.1), fun n => (all[n]?.map (·.2.1)).getD .anonymous⟩, fun n => (all[n]?.map fun x => recorded x.2.2 n).getD #[`unknown])

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mode :: rest := args | return
  if mode == "axioms" then
    let rows := (← IO.FS.lines rest[0]!).map (·.splitOn " ")
    let env ← importModules (rows.map fun r => { module := r[0]!.toName }) {}
    let mut seen : NameSet := {}; let mut ax : NameSet := {}
    for r in rows do for x in r.drop 2 do
      let n := r[1]!.toName ++ x.toName; let mut todo := [n]
      while true do
        let c :: t := todo | break
        todo := t
        if seen.contains c || far ((Env.of env).mod c) then continue
        seen := seen.insert c
        let some i := env.find? c | throw (IO.userError s!"no {c}")
        if i matches .axiomInfo _ then ax := ax.insert c
        todo := i.getUsedConstantsAsSet.toList ++ (match i with | .inductInfo d => d.ctors | _ => []) ++ todo
      IO.println s!"{n} {ax.toArray.qsort Name.lt}"
    return
  let line (env : Env) (n m : Name) : M String := do
    let h ← const env n
    return s!"{n} {m} {if (env.find? n).any fun | .thmInfo _ | .axiomInfo _ => true | _ => false then "theorem" else "def"} {h.1}-{h.2}"
  if mode == "check" then
    let given := (← IO.FS.lines rest[0]!).map fun l => let w := l.splitOn " "; (w[0]!.toName, w[1]!.toName)
    let (env, axioms) ← read (given.map (·.2)).toList
    return ← (given.qsort (Name.lt ·.1 ·.1)).forM (fun (n, m) => do IO.println s!"{← line env n m} {axioms n}") |>.run' {}
  let env ← importModules (rest.toArray.map ({ module := ·.toName })) {}
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if [`Transfer, `SailArm, `SailX86].contains m.getRoot && !far m then
      for c in d.constants do
        for x in c.getUsedConstantsAsSet do if far ((Env.of env).mod x) then names := names.insert x
  (names.toArray.qsort Name.lt).forM (fun n => do IO.println (← line (.of env) n ((Env.of env).mod n))) |>.run' {}
