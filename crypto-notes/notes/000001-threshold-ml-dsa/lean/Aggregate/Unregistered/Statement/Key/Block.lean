import Aggregate.Circuit.Statement.WordBytes
import Aggregate.Unregistered.Statement.Key.BlockDefs
import Aggregate.Unregistered.Statement.Key.Fips
/-! # The meaning of the block circuit

This module states what the block circuit of section 4 of specs/unregistered-keys.md must mean. An
assignment `z` gives the words of one block. The inputs are rho at lane 30, steps 120 to 123, and the index word D at
lane 30, step 124, and the output is the words at lane 31, steps 0 to 91. For D = s + 256 r with r and s below 256,
the statement `BlockStmt` says that the inputs extend to a solution exactly if RejNTTPoly of FIPS 204, on the seed
from rho, r and s, ends with at most 24 rejected draws, and that the output is then the one result of RejNTTPoly. The
check `blockCirc.check` is that of a slot in use. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ

/-- The seed rho as 32 bytes. They are the bytes of the four words of `z` at lane 30, steps 120 to 123. -/
def rhoB (z : ℕ → W) : List Octet := wbytes z (fun i => word 30 (120 + i)) 4

/-- The index word of `z`, at lane 30, step 124, names the polynomial in row `r` and column `s` of the matrix A. Both `r`
and `s` are below 256, and the word equals s + 256 r. -/
def Names (z : ℕ → W) (r s : ℕ) : Prop := r < 256 ∧ s < 256 ∧ (z (word 30 124)).toNat = s + 256 * r

/-- Coefficient `n` of the block's output, as a number of 23 bits. For e < 23, its bit e is bit n mod 64 of the word at
lane 31, step floor(n / 64) + 4 e. -/
def coef (z : ℕ → W) (n : ℕ) : ℕ :=
  ∑ e ∈ Finset.range 23, ((z (word 31 (n / 64 + 4 * e))).getLsbD (n % 64)).toNat * 2 ^ e

/-- The word numbers that a solution may choose. They are all numbers below `word 30 120`, where rho starts, and the
output words at lane 31, steps 0 to 91. -/
def Written (j : ℕ) : Prop := j < word 30 120 ∨ (word 31 0 ≤ j ∧ j < word 31 92)

/-- The relation `RejNTTPoly` (FIPS 204, Algorithm 30) has at most one result for each seed. Two results on one seed have
the same coefficients and the same count of rejected draws. -/
def RejOne : Prop := ∀ seed a n a' n', RejNTTPoly seed a n → RejNTTPoly seed a' n' → a = a' ∧ n = n'

/-- Soundness of the block circuit. Let the index word of `z` name row `r` and column `s`, and let `z` pass
`blockCirc.check`. Then `RejNTTPoly` on the seed `seedOf (rhoB z) r s` returns the 256 coefficients `coef z 0` to
`coef z 255`. It rejects at most 24 draws on the way. -/
def BlockSound : Prop :=
  ∀ (z : ℕ → W) (r s : ℕ), Names z r s → blockCirc.check z →
    ∃ n ≤ 24, RejNTTPoly (seedOf (rhoB z) r s) ((List.range 256).map (coef z)) n

/-- Completeness of the block circuit. Let the index word of `z₀` name row `r` and column `s`. Let `RejNTTPoly` on the
seed `seedOf (rhoB z₀) r s` have a result with at most 24 rejected draws. Then some `z` passes `blockCirc.check` and
agrees with `z₀` on every word outside `Written`. -/
def BlockComplete : Prop :=
  ∀ (z₀ : ℕ → W) (r s : ℕ) (a : List ℕ) (n : ℕ), Names z₀ r s → RejNTTPoly (seedOf (rhoB z₀) r s) a n → n ≤ 24 →
    ∃ z, (∀ j, ¬ Written j → z j = z₀ j) ∧ blockCirc.check z

/-- The meaning that section 4 of specs/unregistered-keys.md requires of the block circuit. It is the
conjunction of `RejOne`, `BlockSound` and `BlockComplete`: RejNTTPoly has at most one result, and the circuit is sound
and complete for it under the cut at 24 rejected draws. -/
def BlockStmt : Prop := RejOne ∧ BlockSound ∧ BlockComplete

end Aggregate.Circuit.Unregistered
