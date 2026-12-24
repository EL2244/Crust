import Rime.Counted.Proof.Bytes.Test
import Rime.Counted.Proof.Lattice.Cover
import Rime.Counted.Proof.Samplers.Stub
import Rime.Counted.Proof.Steering.StubHash
open Cost Rime.Counted.Strings
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len len_sized)
variable (x : Caps)
@[irreducible] def typedSteps : ℕ := 700000 + 66 * 6658 + 3
@[irreducible] def typedText : ℕ := 1101004
theorem typed_row : Made 1101000 fun c => Fact (x.ρ ∈ Rime.rows) → ∀ E a (y : Bytes) w, sized a y w →
    Ev E w (typed x y) (sized 2) c (700000 + 66 * a) := Made.under fun h => typed_at h.out
theorem typed_use : Made typedText fun c => ∀ E φ [Lends E x φ] y w, len 832 y w → Ev E w (Typed x y) (sized 2) c typedSteps :=
  ⟨_, fun E φ L y w p => by
    have := (typed_row x).spec ⟨L.row⟩ E _ y w (len_sized p)
    exact ((inferInstance : Ev E w (¬ typed x y) _ _ _).test (by rw [typed_sort L.row, not_not]; rfl)).le (by rw [typedSteps]; decide +kernel),
    Sized.out.trans (by rw [typedText]; decide +kernel)⟩
def wideSteps : ℕ := 31109300
def chalSteps : ℕ := 2546000
def aimSteps : ℕ := 58236200
def spotSteps : ℕ := 462256100
def pointSteps : ℕ := 124500
def pickSteps : ℕ := 53950600
end Rime.Counted.Lattice
