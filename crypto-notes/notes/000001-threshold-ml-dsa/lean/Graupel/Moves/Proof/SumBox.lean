import Graupel.Adaptive.Whole.Proof.SumBox
import Graupel.Moves.Proof.SumPlan
/-! # Across resharing under adaptive corruption: a box for vectors of sums

A request names a vector of sums with its honest signers, their shares and the centres. The real box adds the noisy
values on fresh bytes, and the simulator draws around the centres. A corruption writes the bytes at the machine's points. -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Graupel.Adaptive
open scoped ENNReal
variable {L : Line}

/-- Ask for a vector of sums over the signers H with the shares f and the centres t, or corrupt a machine. -/
inductive Ask (L : Line)
  | close (k : Kind) (y : Family L k) (H : Finset Party) (f : Party → RQ) (t : Fin k.n → ℝ) | corrupt (m : Seat L)
/-- The sums modulo m, or all coins that were written so far. -/
abbrev Ask.Reply : Ask L → Type | close k .. => Fin k.n → ℤ | corrupt _ => Tab (Place.Ans (L := L))
/-- The distance from x to the multiples of m. -/
def off (m : ℕ) (x : ℝ) : ℝ := |x - m * round (x / m)|
/-- The vector has an honest signer, and its centres lie near the scaled sums of the parts. -/
def Good (k : Kind) (y : Family L k) (H : Finset Party) (f : Party → RQ) (t : Fin k.n → ℝ) : Prop :=
  H.Nonempty ∧ ∑ i, off k.m (t i - k.m * ((∑ j ∈ H, y.part j (f j) i).val / Q)) ^ 2 ≤ k.room
/-- A vector that the real box gave: its honest signers and their bytes. -/
structure Given (L : Line) where (k : Kind) (y : Family L k) (H : Finset Party) (u : Party → Fin k.n → NoiseBytes)
/-- The machine m is one of two or more honest signers H of committee c. -/
abbrev Within (m : Seat L) (c : L.Place) (H : Finset Party) : Prop := c = m.1 ∧ m.2 ∈ H ∧ 2 ≤ #H
/-- Writes the bytes of the machine m at its points. -/
def shows (m : Seat L) : List (Given L) → Tab (Place.Ans (L := L)) → Tab (Place.Ans (L := L))
  | [], W => W
  | a :: l, W => shows m l (if Within m a.y.c a.H then update W (a.y.place m.2) (some (a.k.coins (a.u m.2))) else W)
/-- The vector once m is corrupted. -/
def Given.drop (m : Seat L) (a : Given L) : Given L := if Within m a.y.c a.H then { a with H := a.H.erase m.2 } else a
variable (E : Evaluator)
/-- The real box. It keeps the vectors and the written coins. -/
def realBox : (x : Ask L) → List (Given L) × Tab (Place.Ans (L := L)) → PMF (x.Reply × List (Given L) × Tab (Place.Ans (L := L)))
  | .close k y H f t, (l, W) => if Good k y H f t then (unif (Party → Fin k.n → NoiseBytes)).map fun u =>
      (fun i => (∑ j ∈ H, smudge E k.noise k.m (y.part j (f j) i) (u j i)) % k.m, ⟨k, y, H, u⟩ :: l, W)
    else .pure (0, l, W)
  | .corrupt m, (l, W) => .pure (shows m l W, l.map (Given.drop m), shows m l W)
/-- The links of the machine m, each on the share that was named for its chain. -/
def linked (m : Seat L) : List (Chain L × (Party → RQ)) → Tab (Place.Ans (L := L)) →
    PMF (List (Chain L × (Party → RQ)) × Tab (Place.Ans (L := L)))
  | [], W => .pure ([], W)
  | a :: l, W => if Within m a.1.y.c a.1.H then (a.1.link E m.2 (a.2 m.2)).bind fun r =>
      (linked m l (update W (a.1.y.place m.2) (some (a.1.k.coins r.1)))).map fun s => ((r.2, a.2) :: s.1, s.2)
    else (linked m l W).map fun s => (a :: s.1, s.2)
/-- The simulator. It keeps the chains with their shares, and the written coins. -/
def simBox : (x : Ask L) → List (Chain L × (Party → RQ)) × Tab (Place.Ans (L := L)) →
    PMF (x.Reply × List (Chain L × (Party → RQ)) × Tab (Place.Ans (L := L)))
  | .close k y H f t, (l, W) => if Good k y H f t then (each 128 fun _ => each k.n fun _ => roundCoin k.noise.bits).bind fun e =>
      (each k.n fun i => k.veil (t i + ∑ j ∈ H, (e j i : ℝ) / 2 ^ k.noise.bits)).bind fun c =>
        (each k.n fun i => gauss (left k.width k.hidden #H) (c i)).map fun r =>
          (fun i => r i % k.m, (⟨k, y, H, e, fun i => r i - c i⟩, f) :: l, W)
    else .pure (0, l, W)
  | .corrupt m, (l, W) => (linked E m l W).map fun r => (r.2, r)
/-- Marks the requests of the kind k. -/
def Ask.is (k : Kind) : Ask L → Bool | close k' .. => decide (k' = k) | corrupt _ => false
/-- Vectors of sums show their centres alone. -/
def Veiled : Prop := ∀ (E : Evaluator) (L : Line) (α : Type) (p : Prog (Ask L) Ask.Reply α) (fin : α → ℝ≥0∞),
  (∀ k, p.Calls (Ask.is k) (2 ^ 60)) → (∀ b, fin b ≤ 1) →
  mean (lawWith (realBox E) p ([], fun _ => none)) (fun r => fin r.1) ≤
    (.ofReal 1.03 * mean (lawWith (simBox E) p ([], fun _ => none)) fun r => fin r.1) ^ (4095 / 4096 : ℝ)
end Graupel.Reshare.Moves.Sums
