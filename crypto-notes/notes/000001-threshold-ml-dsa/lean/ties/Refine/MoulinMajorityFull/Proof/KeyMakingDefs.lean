import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin MoulinMajority
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def scaleAt (cls : Params) (b : ℕ) : ℤ := if 5 ≤ b then (cls.scales.val[1]!).val else (cls.scales.val[0]!).val
def ScalesOf (cls : Params) (r : Row) : Prop := ∀ b, scaleAt cls b = (if b < 5 then r.sc1 else r.sc2 : ℕ)

def slotOf (mirrored : Bool) (k : ℕ) : ℕ := if mirrored then 255 - k else k

def gramRest (r : Row) (half : ℕ → Fp) : MoulinMajority.Program Fp ((ℕ → Fp) × Fp) := do
  let gm := below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)
  let low (i _ : ℕ) : Fp := ((r.sc1 : Fp) ^ 2)⁻¹ • gm i
  pure (gm, (← maskedOpen false 1 ((List.range 127).map fun i => (low (i + 1), low (i + 1))) 0) 0)

theorem gram_eq (r : Row) (s : ℕ → Fp) : MoulinMajority.gram r s = maskedOpen true 128 ((List.range 11).map fun b =>
    (fun k => scaleOf r b ^ 2 • slot s b k, fun k => slot s b (255 - k))) 0 >>= gramRest r := rfl

def capPairs (l : ℕ → ℕ → Fp × Fp) : Pairs Fp :=
  [(fun i => (l (2 * i) 0).2, fun i => (l (2 * i) 1).1), (fun i => -(l (2 * i + 1) 0).2, fun i => (l (2 * i + 1) 1).1)]
def capVals (l : ℕ → ℕ → Fp × Fp) (o : ℕ → Fp) (cap : ℕ → ℕ) (i : ℕ) : Fp :=
  (l (2 * i) 0).1 - (l (2 * i + 1) 0).1 + if (o i).val < cap i then 1 else 0
def segsAt (K : List (List (Fp × Fp))) (n j : ℕ) : Fp × Fp := (K.getD n []).getD j 0

def goodIn (f : ℕ → Fp) (k : ℕ) : List ℕ := (List.range k).filter fun i => f i = 1

theorem goodIn_succ (f : ℕ → Fp) (k : ℕ) : goodIn f (k + 1) = goodIn f k ++ if f k = 1 then [k] else [] := by
  unfold goodIn; rw [List.range_succ, List.filter_append]; by_cases q : f k = 1 <;> simp [q]

end Refine.MoulinMajorityFull.Key
