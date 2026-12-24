import Nunatak.Engine.Statement.Basic
import Nunatak.Engine.Statement.Check
/-! # The check over the engine's field

The engine runs the distributed proof of `Statement.Check` with bits as the small ring and a field `F` of characteristic
two. These are the functions of that file on the engine's types: a stream of 512 draws, a level's values as 128 places,
and the nodes of `F`. A draw past 512, or a value past 128, reads as zero, which the engine's sizes never reach. -/
noncomputable section
namespace Nunatak.Engine.Check.Field
open Classical

variable (F : Field₂)

/-- A bit as an element of the field. -/
def ofBit : ZMod 2 →+* F.E := ZMod.castHom (dvd_refl 2) F.E

/-- The nodes of the field as a sequence: `nd k` for `k < 2^16`, and zero after. -/
def nodes : ℕ → F.E := fun k => if h : k < 2 ^ 16 then F.nd ⟨k, h⟩ else 0

/-- A stream of 512 draws as a sequence, with zeros after. -/
def stream (st : Stream F) : ℕ → F.E := fun p => if h : p < 512 then st ⟨p, h⟩ else 0

/-- A level's values as a sequence, with zeros after the 128 places. -/
def vals (m : LevelVals F) : ℕ → F.E := fun p => if h : p < 128 then m ⟨p, h⟩ else 0

/-- The prover's message of level `i` (the specification's level `i + 1`); it reads `pts k` for `k < i` alone. -/
def level (pr : List ℕ) (u v l₁ l₂ : ℕ → ZMod 2) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E) (pts : Fin 5 → F.E)
    (i : Fin 5) : LevelVals F :=
  fun p => Check.level (ofBit F) (nodes F) pr u v l₁ l₂ w (stream F st₁) pv pts i p

/-- `V₁`'s final pair `(û, ĝ₁)`. -/
def pair₁ (pr : List ℕ) (u l₁ : ℕ → ZMod 2) (w : ℕ → F.E) (st₁ : Stream F) (pts : Fin 5 → F.E) : FinalPair F :=
  Check.pair₁ (ofBit F) (nodes F) pr u l₁ w (stream F st₁) pts

/-- `V₂`'s final pair `(v̂, ĝ₂)`. -/
def pair₂ (pr : List ℕ) (v l₂ : ℕ → ZMod 2) (w : ℕ → F.E) (msgs : Fin 5 → LevelVals F) (pv : F.E) (pts : Fin 5 → F.E) :
    FinalPair F :=
  Check.pair₂ (ofBit F) (nodes F) pr v l₂ w (fun i => vals F (msgs i)) pv pts

/-- The final test `û v̂ = ĝ₁ + ĝ₂`. -/
def test (a b : FinalPair F) : Prop := Check.test a b

end Nunatak.Engine.Check.Field
