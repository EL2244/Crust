/-
lean --run Plain.lean DIR (through tools/lk plain): reads the modules that are compiled, without loading them. It fails if one under
Sylvanite or Challenge, or of note 000014, registers code, syntax, printing rules (`@[coe]` among them) or anything else that is not listed here; instances are
left to Axioms.lean. It writes to DIR the modules of Meta with only the listed entries, so that the checks run none of their code;
Instrument, Simulate and Num stay whole.
-/
import Lean
open Lean

def listed := "auxRecExt backwardDefeqAttr classExtension inlineAttrs baseExt impureSigExt monoExt monoTypeExt specExtension
  functionSummariesExt specializeAttr declRangeExt defeqAttr deprecatedModuleExt docStringExt eqnInfoExt elabAsElim declMapExt
  deprecatedAttr lintLogExt completionBlackListExt congrKindsExt extExtension funIndInfoExt grindExt instanceExtension
  matcherLikeExt extension simpExtension noConfusionExt noncomputableExt projectionFnInfoExt protectedExt sparseCasesOnExt
  trivialStructureInfoExt specCacheExt ctorLayoutExt impureTrivialStructureInfoExt impureTypeExt metaExt modPkgExt moduleDocExt
  extraModUses sparseCasesOnInfoExt namespacesExt structureExt exportedAxiomsExt recExt reducibilityCore indirectModUseExt
  sineQueNon symbolFrequency scalar_tac_simps specMap stepMap globalSimpExt rust_loop rust_loop_body".split Char.isWhitespace |>.toList.map toString

unsafe def main (args : List String) : IO UInt32 := do
  let out : System.FilePath := args.head!
  let mut bad := 0
  for (pkg, top) in [("", "Sylvanite"), ("", "Challenge"), ("", "Meta"), (".lake/standards/", "Standards"), (".lake/standards/", "Forms")] do
    unless ← System.FilePath.isDir (pkg ++ top) do continue
    for f in ← System.FilePath.walkDir (pkg ++ top) do
      let f : System.FilePath := (f.toString.drop pkg.length).toString
      let o := (pkg ++ ".lake/build/lib/lean" : String) / f.withExtension "olean"
      unless f.extension == some "lean" && (← o.pathExists) do continue
      let (d, _) ← readModuleData o
      let ok (n : Name) := listed.contains n.getString! && (n.getString! != "extension" || n == `Lean.Meta.Match.Extension.extension)
      if top == "Meta" then
        let whole := ["Meta/Instrument.lean", "Meta/Simulate.lean", "Meta/Num.lean"].contains f.toString
        let entries := d.entries.filter fun (n, _) => whole || ok n && ![`Lean.IR.declMapExt, `Lean.Meta.instanceExtension].contains n
        IO.FS.createDirAll (out / f).parent.get!
        saveModuleData (out / f.withExtension "olean") (f.withExtension "").toString.toName { d with entries }
        continue
      for (n, es) in d.entries do
        -- Local notation leaves the name of its syntax kind.
        let kind (e : EnvExtensionEntry) := (unsafeCast e : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) matches .global (.kind _)
        -- The notation of note 000014, whose lines tools/lint.py lists.
        let notation_ := ["Standards/Basic.lean", "Standards/Fips202.lean"].contains f.toString &&
          ["parserExtension", "macroAttribute", "appUnexpanderAttribute", "inheritDocStringExt"].contains n.getString!
        unless es.isEmpty || ok n || notation_ || n == `Lean.Parser.parserExtension && es.all kind ||
            n == `Lean.Meta.defaultInstanceExtension && es.all fun e => (unsafeCast e : Meta.DefaultInstanceEntry).className.getRoot == `Sylvanite do
          bad := bad + 1
          IO.println s!"{f}: registers {n}"
  return if bad == 0 then 0 else 1
