import Refine.Serac.Statement.Turns
import Refine.Serac.Statement.Tables
import Refine.Serac.Statement.Items
import Rust.Serac.Funs.Items
/-! # What batches of nonces and pools of kits share

The head of section 3 of specs/serac.md, and the guards of section 10. A program is a script of calls on the engine's builder, taken as they return. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open seed_engine (Abort keys.Terms keys.Keys name.Salt name.Request run.Run)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word vec)
open Refine.NunatakCores (Build Build.source Build.open Build.product Build.turn word32 Serves preparing)

/-- The gates of a program, with sums. -/
abbrev sums := nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic
/-- The profile fits the terms, the first kind has one slot, and T signers lie among the preparers. The count lies from 1 to most. -/
def Takes (p : profile.Profile) (t : keys.Terms) (S A count most : ℕ) : Prop :=
  Serves t p.cores ∧ (p.kind = .First → slots p = 1) ∧ (members S).card = T p ∧ (members A).card = preparing p.cores ∧
    members S ⊆ members A ∧ 1 ≤ count ∧ count ≤ most
/-- The first f + 1 of the helpers and then the signers. -/
def narrow (p : profile.Profile) (S A : ℕ) : ℕ := (((NunatakCores.order S A).take (f p + 1)).map (2 ^ ·)).sum
/-- The items of slot s, and the slots that hold one. -/
def inSlot (p : profile.Profile) (count s : ℕ) : ℕ := ((List.range count).filter (· % slots p = s)).length
def filled (p : profile.Profile) (count : ℕ) : List ℕ := List.range (min (slots p) count)
/-- The calls run slot by slot. -/
def bySlot {α : Type} (p : profile.Profile) (count : ℕ) (x : ℕ → Build α) : Build (List α) :=
  (filled p count).mapM fun s => do Build.turn s; x (inSlot p count s)
/-- A source ϱ modulo 2^n, and the open place ϱ² + ϱ. -/
def square (A n lanes : ℕ) : Build (Wire × Public) := do
  let ϱ ← Build.source .All (.Z (word n)) lanes
  pure (ϱ, ← Build.open (Build.product ϱ ϱ (some ϱ)) A)
/-- The program with no call. All preparers A form the wide panel. In the sealed form U holds the guards and is the narrow panel. -/
def blank (p : profile.Profile) (t : keys.Terms) (A few U : U32) : Result Program := do
  let c ← Program.new t ⟨A, 0#u32, A, if p.sealed then U else few, slots p = 1⟩
  if p.sealed then seed_engine.program.sealed.Program.guard c U false else pure c
/-- The names and the plan that a script gives, or the refusal of the engine. The signers S are the guards. -/
def planned {α : Type} (p : profile.Profile) (t : keys.Terms) (S A : U32) (script : Build α) : Result (Answer (α × Plan)) := do
  let start ← blank p t A (word32 (narrow p S.val A.val)) S
  let (names, c) ← script ⟨start, A⟩
  let a ← Program.finish c.program
  match a with
  | .Ok P => .ok (.Ok (names, P))
  | .Err e => .ok (.Err e)
/-- Join, on the names and plan l. The request has the kid of the share and no outsiders, and held is empty. -/
def joins {α : Type} (sh : key.Share) (k : keys.Keys) (salt : name.Salt) (q : name.Request) :
    Answer (α × Plan) → Result (Answer ((run.Run × α) × alloc.vec.Vec U8))
  | .Err e => .ok (.Err e)
  | .Ok l => if q.kid ≠ sh.group.kid ∨ k.me ≠ sh.me ∨ q.outsiders.val ≠ 0 then .ok (.Err .Order) else do
    let a ← run.Run.start k salt q nothing l.2
    match a with
    | .Ok a => .ok (.Ok ((a.1, l.1), a.2))
    | .Err e => .ok (.Err e)
/-- Item y lies in slot y mod κ, as item number y / κ there. -/
def seat (p : profile.Profile) (y : ℕ) : ℕ × ℕ := (y % slots p, y / slots p)

end Refine.Serac
