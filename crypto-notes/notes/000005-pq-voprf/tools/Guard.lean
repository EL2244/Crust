/-
A plugin of Lean for the builds of gate.sh (tools/lk). After each command of a module of Sylvanite, Challenge, References or note 000014, it stops Lean if the module
has a definition whose type names one of Lean's own types. Lean runs a constant whose type is written Syntax if an autoParam names it.
The constants _auto that Lean makes for `:= by tactic` pass; tools/Syntax.lean refuses such names in the source.
-/
import Lean
open Lean Elab Command

def stop : CommandElabM Unit := do
  let env ← getEnv
  unless [`Sylvanite, `Challenge, `References, `Standards, `Forms].contains env.mainModule.getRoot do return
  for c in ← env.getLocalConstantInfos (skipTheoremSubDecls := true) do
    if c.kind == .thm || c.name.components.any (·.toString.startsWith "_auto") then continue
    for n in c.toConstantVal.type.getUsedConstants do
      if [`Lean, `IO, `EIO, `BaseIO, `EST].contains n.getRoot && ![`Lean.Order, `Lean.Grind, `Lean.Omega, `Lean.Macro, `Lean.ParserDescr,
          `Lean.TrailingParserDescr, `Lean.PrettyPrinter.Unexpander].any (·.isPrefixOf n) then
        IO.FS.writeFile "/dev/stderr" s!"guard: refused: {c.name} has a type with {n}\n"
        IO.Process.exit 1

builtin_initialize
  commandElabAttribute.tableRef.modify fun (t : KeyedDeclsAttribute.Table CommandElab) =>
    SMap.fold (fun t k es => t.insert k (es.map fun e => { e with value := fun s => try e.value s finally stop })) t t
