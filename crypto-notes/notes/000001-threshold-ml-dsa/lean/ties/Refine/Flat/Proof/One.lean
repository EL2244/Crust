import Refine.Flat.Proof.Held
import Refine.Flat.Proof.Tape
import Aggregate.Flat.Statement.Digest
/-! # The whole check at category 1, in the order of the code -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate
open Aggregate.Flat (cat Digested six four)
open Aggregate.Iop.Fields (K E2 E4 lam U)

/-- The first root, and the first points with their halves. -/
def firstOne : Act (Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) := do
  let root ← recv quad
  let pt ← draws 0 (Decode.points e2 5)
  need (Distinct pt)
  let hv ← recv (Decode.points e2 5)
  pure (root, pt, hv)
/-- The ring switch and the opening of a table of 2^mu words, for the value v of its bits at the points rp and bit. -/
def openOne (mu cols : ℕ) (lvs : List Lv) (f : Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) (rp bit : ℕ → E2) (v : E2) :
    Act Unit := do
  let s ← recv (list e2 64)
  need (∑ z : Fin 64, eqv 6 bit z * s z = v)
  let δ ← Ref.ground (powG 6) (reads e2 6)
  levels cols (fun q => ∑ y ∈ range (2 ^ mu), eqv mu q y *
      ∑ i ∈ range 64, eqv 6 (pt0 δ) i * eqPt mu (fun b => rp b ^ 2 ^ i) (bitsOf y)) 0 mu lvs f.1
    ⟨∑ i ∈ range 64, eqv 6 (pt0 δ) i * ∑ z : Fin 64, algebraMap K E2 (Fields.β z) * s z ^ 2 ^ i, [], [], [], [],
      f.2.1, f.2.2, f.2.1, 0⟩

variable (g : Cell Srt → Val) (dig : Bool) (S : Digested) (lvs : List Lv) (cols bits : ℕ)
/-- The zerocheck, the opening and the test that nothing is left. -/
def restOne (f : Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) (l₀ : Inner.Link E4) : Soft Tx Unit := do
  let c ← wholeBoolean (tapeOne g) S (algebraMap E2 E4 U) l₀ none (fun _ => []) 18 19 21
  lifted g (openOne (S.n + 13) cols lvs f
    (fun k => lam 0 (cat (S.n - 6) c.1 (cat 13 c.2.1 (drop (S.n - 6) c.1)) k)) (fun k => lam 0 (drop 13 c.2.1 k)) (lam 0 c.2.2))
  lifted g fun t => need (t.taken = bits ∧ t.rest = []) t
/-- The check after the known words. -/
def checkOne : Soft Tx Unit := do
  let _ ← (tapeOne g).words 1
  let f ← lifted g firstOne
  let o ← heldFront (tapeOne g) six four dig S 8 6 18
  restOne g S lvs cols bits f (o.2.planes S.r S.high)
  Soft.need (WholeTests six four dig S o.1 o.2)

end Refine.Flat
