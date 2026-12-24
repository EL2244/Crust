import ExactSeeds.Joined.Statement.WholeMoved
import SeedEngine.Specified.Statement.Whole
/-! # The engine as specified under another corrupt set

The types of the engine and of its set-up name the corrupt set. This file moves the hashing and streaming of `SeedEngine.Specified`, and the filling of strings,
to another such set, field by field,
as `Joined.Statement.Deployed` and `WholeMoved` move programs, labels and the set-up. -/
noncomputable section
namespace ExactSeeds.Joined.Move
open SeedEngine (Setting)
open SeedEngine.Specified (Hashing Streaming Dealing)
open SeedEngine.Setup.Setting (Hedging)

section Engine
variable {E : Setting} (C : Finset E.H)
/-- Pages, their numbers and fresh bytes stay. -/
@[reducible] def hashing (Y : Hashing E) : Hashing (setting E C) :=
  { Page := Y.Page, No := Y.No, first := Y.first, join := Y.join, Fresh := Y.Fresh, Beside := Y.Beside }
/-- Streams have the same types, and programs read them and show time as in the deployment. -/
@[reducible] def streaming {Y : Hashing E} (K : Streaming Y) : Streaming (hashing C Y) where
  Key := K.Key
  Other := K.Other
  reach l := K.reach (l.map (label C) id)
  Plain l := K.Plain (l.map (label C) id)
  read P u y := value C u (K.read (program (E := setting E C) E.corrupt P) _ y)
  seeds u h := by
    obtain ⟨n, U, e⟩ := K.seeds _ h
    cases u <;> cases e
    exact ⟨_, _, rfl⟩
  Shown := K.Shown
  shown P u y := K.shown (program (E := setting E C) E.corrupt P) _ y
/-- A party fills a string as in the deployment. -/
def fill (f : E.Fill) : (setting E C).Fill := fun P j r m e =>
  f (program (E := setting E C) E.corrupt P) j r (msg (E := setting E C) E.corrupt m) e
end Engine

variable {P : SeedEngine.Setup.Setting} (D : Finset P.H)
end ExactSeeds.Joined.Move
