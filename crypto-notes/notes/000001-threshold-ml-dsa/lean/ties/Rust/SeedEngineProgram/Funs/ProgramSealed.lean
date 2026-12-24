-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineProgram.Types
import Rust.SeedEngineProgram.Models
import Rust.SeedEngineProgram.Funs.Program
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::sealed::{seed_engine::program::Program}::guard]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Program.guard
  (self : program.Program) (guards : Std.U32) (lean : Bool) :
  Result program.Program
  := do
  let b ← alloc.vec.Vec.is_empty Global self.plan.steps
  let b1 := core.option.Option.is_none self.plan.seals
  let self1 ← program.Program.need self (b && b1)
  let i ← lift (~~~ self.plan.parties.preparers)
  let i1 ← lift (guards &&& i)
  let i2 ← core.num.U32.count_ones guards
  let i3 ← lift (UScalar.cast .Usize i2)
  let self2 ←
    program.Program.need self1 ((i1 = 0#u32) && (i3 > self.plan.terms.f))
  let self3 ←
    program.Program.need self2 (((¬ self2.plan.run) && (¬ lean)) || (guards =
      self.plan.parties.preparers))
  let self4 ←
    program.Program.need self3 ((¬ lean) || ((self.plan.terms.slots > 1#usize)
      && (¬ self3.plan.run)))
  let b2 ← program.firm.Plan.is_firm self4.plan
  let self5 ← program.Program.need self4 (¬ b2)
  ok
    {
      self5
        with
        plan :=
          {
            self5.plan
              with
              seals :=
                (some
                  {
                    guards,
                    lean,
                    forced := (alloc.vec.Vec.new Std.Usize),
                    on := false
                  })
          }
    }

/-- [seed_engine::program::sealed::{seed_engine::program::Program}::seal]:
    Source: 'seed-engine/src/program/sealed.rs' -/
def _root_.seed_engine.program.sealed.Program.seal
  (self : program.Program) (on : Bool) : Result program.Program := do
  match self.plan.seals with
  | none => ok { self with refused := true }
  | some seals =>
    ok
      { self with plan := { self.plan with seals := (some { seals with on }) }
      }

end seed_engine
