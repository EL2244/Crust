import Graupel.Flat.Statement.Protocol
import Graupel.Statement.LockHides
import Graupel.Statement.Problems
/-! # Flat Graupel: the problems

Ring-LWE under the opening key, circular security and the lock's module-LWE (Graupel.lockLwe) are those of the base form.
The lock's problem keeps the base's count of 2 ^ 83.6 scalars, since the solvers plant 64 lines of each matrix, of which six are read. The generator has nine
residues here, and Corollaries reduces it to LWE.
Two problems are new: the lock's module-LWE with no cap on samples, for the last
lock secret, and module-LWE on the unlock key. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common

/-- The generator, for 2 ^ 64 blocks. Each call gives fresh streams with the block of the seed, or with a block on uniform
residues. A block reads nine residues at each slot, which is 9/8 of the base's count. -/
def generator (real : Bool) : Game Unit (fun _ : Unit => Streams × Clear) Bool :=
  oracleGame (2 ^ 64) (unif GeneratorSeed) fun K _ => (unif Streams).bind fun α =>
    (if real then pure (generate K α) else freshClear).map (α, ·)
/-- The problem of the last lock secret: the samples of lockLwe, with no cap. Costs counts the rows that the solver asks
for, which grow with the adversary's oracle calls and messages. That count is part of the assumption. It is
2 ^ 139.6 scalars at 2 ^ 128 calls, and no table of estimates prices the problem there. -/
abbrev lastLwe : Bool → Game Unit (fun _ : Unit => LockSample) Bool := Lock.problem (2 ^ 400)
/-- 1,280 reals modulo P ^ 4 on the grid 1 / (q 2 ^ bits), in units of the grid. -/
def Masks (bits : ℕ) : Type := Vec 5 (ZMod (q * 2 ^ bits * P4))
instance (bits : ℕ) : NeZero (q * 2 ^ bits * P4) := ⟨by positivity⟩
instance (bits : ℕ) : Fintype (Masks bits) := inferInstanceAs (Fintype (Fin _ → _))
instance (bits : ℕ) : Nonempty (Masks bits) := ⟨fun _ => 0⟩
/-- M uk + e, for errors from the discrete Gaussian of width 216 on the grid. -/
def unlockMasks (bits : ℕ) (M : ZMatrix) (uk : UnlockKey) : PMF (Masks bits) :=
  (each _ fun _ => gauss (216 * (q * 2 ^ bits))).map fun e i => (q * 2 ^ bits * (zProduct M uk i).val : ℕ) + (e i : ℤ)
/-- Module-LWE of rank 11 modulo P ^ 4 and X ^ 256 + 1, on one matrix of five rows. The secret has 2,816 signs from
unlockKeys. The solver gets M with M uk + e, or with uniform values. -/
def unlockProblem (bits : ℕ) (real : Bool) : Game Unit (fun _ : Unit => ZMatrix × Masks bits) Bool :=
  oracleGame 1 unlockKeys fun uk _ => (unif ZMatrix).bind fun M =>
    (if real then unlockMasks bits M uk else unif _).map (M, ·)
abbrev unlockLwe := unlockProblem 400

variable {E : Evaluator} (F : Primitives E)
/-- A call names a key by a pair of parties, and an input. -/
abbrev PrfCall := (Party × Party) × PrfInput
abbrev PrfCall.Ans (c : PrfCall) : Type := c.2.Ans
def PrfInput.dist : (x : PrfInput) → PMF x.Ans
  | pad .. | coins _ _ (.noise _) _ | coins _ _ .opener _ => unif _
/-- The PRF under independent uniform keys, or independent random functions. -/
def prf : Bool → Game Unit PrfCall.Ans Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Party × Party → Key)))
      (fun c K => pure (F.prf (K c.1) c.2, K)) fun b _ => pure b
  | false => .on (V := PrfCall.Ans) (fun c => c.2.dist) (pure ((), ())) (fun c u => (·, u) <$> call c) fun b _ => pure b
/-- The chance that B finds two inputs with one hash. -/
def collision (B : Closed (Option (HashInput E × HashInput E))) : ℝ :=
  odds ((fun o => decide (∃ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) <$> B)
end Graupel.Flat
