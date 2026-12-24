import Graupel.Adaptive.Whole.Proof.SumPlan
/-! # Graupel under adaptive corruption: a box for vectors of sums

A request names a vector of sums with its plaintexts. The real box adds the honest signers' noisy values on fresh bytes,
and the simulator draws around the plaintexts. A corruption shows the share and writes the bytes at the party's points. -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive
open scoped ENNReal

/-- Ask for a vector of sums with the plaintexts t, scaled to the modulus, or corrupt a party. -/
inductive Ask | close (k : Kind) (y : Family k) (t : Fin k.n → ℝ) | corrupt (i : Party)
/-- The sums modulo m, or the share with all coins that were written so far. -/
abbrev Ask.Reply : Ask → Type | close k .. => Fin k.n → ℤ | corrupt _ => RQ × Tab Place.Ans
/-- The cap on the squared errors of one vector. The lock has a little room for its mask, which is rounded to a grid. -/
def Kind.room : Kind → ℝ
  | wide | narrow => SmudgeStep.nonce.cap 128 | value => SmudgeStep.value.cap 128 | response => SmudgeStep.response.cap 128
  | lock => 1.00001 * SmudgeStep.lock.cap 128
/-- The vector has n or more signers, its parts are those of openings of Shamir shares, and its errors meet the cap. -/
def Good (n : ℕ) (key : RQ) (k : Kind) (y : Family k) (t : Fin k.n → ℝ) : Prop := n ≤ #y.S ∧ ∃ x : Fin k.n → Opening,
  (∀ i, (x i).d = k.noise ∧ (x i).m = k.m ∧ (x i).S = y.S ∧ (x i).t = t i ∧ ∀ j v, (x i).part j v = y.part j v i) ∧
  ∑ i, (x i).error key ^ 2 ≤ k.room
/-- A vector that the real box gave: its honest signers and their bytes. -/
structure Given where (k : Kind) (y : Family k) (H : Finset Party) (u : Party → Fin k.n → NoiseBytes)
/-- Writes the bytes of party j at its points. -/
def shows (j : Party) : List Given → Tab Place.Ans → Tab Place.Ans
  | [], W => W
  | a :: l, W => shows j l (if j ∈ a.H then update W (a.y.place j) (some (a.k.coins (a.u j))) else W)
variable (E : Evaluator) (n : ℕ) (key : RQ)
/-- The real box on the shares f. It keeps the corrupted parties, the vectors and the written coins. -/
def realBox (f : Party → RQ) : (x : Ask) → Finset Party × List Given × Tab Place.Ans →
    PMF (x.Reply × Finset Party × List Given × Tab Place.Ans)
  | .close k y t, (C, l, W) => if Good n key k y t then (unif (Party → Fin k.n → NoiseBytes)).map fun u =>
      (fun i => (∑ j ∈ y.S \ C, smudge E k.noise k.m (y.part j (f j) i) (u j i)) % k.m, C, ⟨k, y, y.S \ C, u⟩ :: l, W)
    else .pure (0, C, l, W)
  | .corrupt i, (C, l, W) => .pure ((f i, shows i l W), insert i C, l.map fun a => { a with H := a.H.erase i }, shows i l W)
/-- The centre c with the hidden part of the noise: an integer Gaussian in the nonce, and the error of the lock. -/
def Kind.veil (k : Kind) (c : ℝ) : PMF ℝ := match k with
  | wide | narrow => (gauss k.hidden c).map Int.cast
  | lock => (lockError (2 ^ 400)).map (c + ·)
  | value | response => .pure c
/-- The simulator, on the state of the layer toSign. -/
def simBox : (x : Ask) → Held → PMF (x.Reply × Held)
  | .close k y t, s => if Good n key k y t then let H := {j ∈ y.S | s.share j = none}
      (s.known y H).bind fun e => (each k.n fun i => k.veil (t i + e.2 i)).bind fun c =>
        (s.draw y H e.1 c).map fun r => (fun i => r.1 i % k.m, r.2)
    else .pure (0, s)
  | .corrupt i, s => ((s.share i).elim (unif RQ) .pure).bind fun v => (links E i v s.chains s.written).map fun r =>
      ((v, r.2), { s with share := update s.share i (some v), chains := r.1, written := r.2 })
/-- Marks the requests of the kind k, and the corruptions. -/
def Ask.is (k : Kind) : Ask → Bool | close k' .. => decide (k' = k) | corrupt _ => false
def Ask.falls : Ask → Bool | close .. => false | corrupt _ => true
/-- No share, no chain and no written coin. -/
def Held.start : Held := ⟨fun _ => none, [], fun _ => none, fun _ => none⟩
/-- Vectors of sums need no honest share. -/
def Veiled : Prop := ∀ (E : Evaluator) (n : ℕ) (key : RQ) (α : Type) (p : Prog Ask Ask.Reply α) (fin : α → ℝ≥0∞), 1 ≤ n →
  p.Calls Ask.falls (n - 1) → (∀ k, p.Calls (Ask.is k) (2 ^ 60)) → (∀ b, fin b ≤ 1) →
  mean (unif _) (fun c => mean (lawWith (realBox E n key (shares n key c)) p (∅, [], fun _ => none)) fun r => fin r.1) ≤
    (.ofReal 1.04 * mean (lawWith (simBox E n key) p .start) fun r => fin r.1) ^ (4095 / 4096 : ℝ)
end Graupel.Falls.Sums
