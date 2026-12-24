import Refine.SeedEngine.Statement.Build
import Refine.NunatakCores.Statement.Keys
import Refine.NunatakCores.Statement.View
import Refine.SeedEngine.Statement.HonestSealed
/-! # Key generation: the program and the values

Algorithm 4 of specs/nunatak-cores.md, with its changes on slots and in the sealed form. -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Wire Public Form)
open seed_engine.keys (Terms)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq matrixVectorNTT intt)
open Build (word set vec source keep given turnTo)

/-! ## The program -/
/-- The wires and public vectors that a holder reads or gives. -/
structure Names where
  (a squares : Wire) (cubes : Public)
  tags : List (Wire × List Wire)
  scaled : Wire
  sigmas : List Wire
  rho : Public
  side : Wire
  t : Public
def product (a b : Wire) : Form := ⟨vec [(a, b)], none, none⟩
def linear (a : Wire) : Form := ⟨vec [], some a, none⟩
/-- All holders, and the holders 0 to f. -/
def all (p : Profile) : U32 := set (2 ^ p.n.val - 1)
def first (p : Profile) : U32 := set (2 ^ T p - 1)
/-- The narrow panel of the engine, which opens ρ. In the sealed form it holds all holders. -/
def few (p : Profile) : U32 := if p.sealed then all p else first p
/-- The calls of Algorithm 4. The 5,632 trits take eight spares. -/
def calls (p : Profile) : Build.Makes Names := do
  let a ← source .All .Residue (word 5640)
  let squares ← keep (product a a) (all p) (word 0)
  let cubes ← Build.open (product a squares) (all p) (word 0)
  let tags ← (List.range p.n.val).mapM fun v => do
    let tag ← source (.Known (word v) (set 0)) .F (word 256)
    let parts ← (List.range p.slots.val).mapM fun s => do
      modify (turnTo (word s))
      source (.Known (word v) (set 0)) .K (word (words p (s + 1) - words p s))
    pure (tag, parts)
  modify (turnTo (word 0))
  let scaled ← given .F (word 256) (word 2) (set 0)
  let sigmas ← tags.mapM fun x => keep (product x.1 scaled) (all p) (word 0)
  let bits ← source .All .Bit (word 256)
  let rho ← Build.open (linear bits) (few p) (word 2)
  let side ← given .Residue (word 1536) (word 3) (set 0)
  let t ← Build.open (linear side) (first p) (word 0)
  pure ⟨a, squares, cubes, tags, scaled, sigmas, rho, side, t⟩
/-- All holders prepare and form the wide panel. The check folds on one slot. In the sealed form all holders are guards. -/
def built (p : Profile) (t : Terms) : Names × seed_engine.program.Program :=
  let c := Build.new t ⟨all p, set 0, all p, few p, decide (p.slots.val = 1)⟩
  calls p (if p.sealed then Build.guard (all p) false c else c)
/-- What stands for kid in salts and request. -/
def standIn (p : Profile) (t : Terms) : Bytes := digest "nunatak-cores/profile" (profileBytes p ++ termBytes t)

/-! ## Values -/
/-- The 32 bytes of 256 opened bits. -/
def seed (v : Vec) : Bytes := pack 1 (v.ks.map fun y => if y = 1 then 1 else 0)
def polys (n : ℕ) (l : List Fq) : Vector Rq n := byPlace n fun i => l[i]!
/-- Coefficient i of (s₁, s₂) is trit i plus three times trit 2,816 + i. -/
def coefficients (y : List Fq) : List Fq := (List.range 2816).map fun i => y[i]! + 3 * y[2816 + i]!
/-- The points of A s₁ + s₂, from transforms. -/
def image (A : Vector (Vector Rq 5) 6) (s₁ : Vector Rq 5) (s₂ : Vector Rq 6) : List Fq :=
  ((Vector.zipWith (Vector.zipWith (· + ·)) (matrixVectorNTT A s₁) s₂).map intt).toList.flatMap (·.toList)
/-- g is the group of ρ and t after the last digest. -/
def IsGroup (p : Profile) (t : Terms) (last : Bytes) (ρ image : Vec) (g : key.Group) : Prop :=
  FitGroup g ∧ g.profile = p ∧ g.holders = t.holders ∧ bytes g.kid.val = digest "seed-engine/keyname" last ∧ rho g = seed ρ ∧
    tOf g = polys 6 image.qs
/-- ρ and t have opened. -/
def Opened (N : Names) (x : ℕ → Vec) : Prop := (x N.rho.val).There ∧ (x N.t.val).There

end Refine.NunatakCores.Keygen
