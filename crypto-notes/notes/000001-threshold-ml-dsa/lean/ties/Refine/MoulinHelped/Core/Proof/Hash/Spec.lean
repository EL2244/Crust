import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Stream.Kept
open MoulinHelped
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std moulin_core Refine.Helped.Code Finset
open Common (Bytes)

/-- The code's name l has the bytes of s. -/
def Spells (l : Str) (s : String) : Prop := hash.spelled l = text s
/-- s is unread and gives the game's stream g. -/
def Opens (s : hash.Stream) (g : MoulinHelped.Stream) : Prop := ∃ t, Unread s t ∧ t.Reads' g 0
/-- s gives the game's stream g from byte start on. -/
def ReadsAt (s : hash.Stream) (g : MoulinHelped.Stream) (start : ℕ) : Prop := ∃ t, StreamIs s t ∧ t.Reads' g start
/-- The four lanes of f give the bytes t 0 to t 3. -/
def FourIs (f : hash.Four) (t : ℕ → Xof) : Prop := ∀ l < 4, f.lanes l = t l
/-- What the lanes below n add at place i. -/
noncomputable def drawnAt (m n count : ℕ) (g : ℕ → MoulinHelped.Stream) (starts : ℕ → ℕ) (adds : ℕ → Bool) (i : ℕ) : ZMod m :=
  ∑ l ∈ range n, if starts l ≤ i ∧ i < starts l + count then
    (if adds l then 1 else -1) * ((g l).draw m (i - starts l) : ZMod m) else 0
end Refine.Helped
