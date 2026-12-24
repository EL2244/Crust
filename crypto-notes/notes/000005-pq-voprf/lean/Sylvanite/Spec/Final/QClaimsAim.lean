import Sylvanite.Spec.Final.QClaimsSharp
import Sylvanite.Spec.Final.Lazy
/-! Finer counts for the reductions on lists: the calls that can hit a hidden input, and the operations. -/
open ENNReal
namespace Sylvanite.Final
open Model Quantum

/-- The kind byte is that of H2 or CHECK. -/
def Aimed (b : Bytes) : Prop := kindOf b = 2 ∨ kindOf b = 4
instance : DecidablePred Aimed := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- At most `q` superposition queries and classical reads of such strings. -/
def Aims {M : Reg Bytes} {G RG α} (A : (Qrom M).Adv G RG α) (q : ℕ) : Prop :=
  A.Cost (fun | .inl (.inl (.query _)) => 1 | .inl (.inr b) => if Aimed b then 1 else 0 | _ => 0) q

/-- These `q` calls, and the check hashes of servers and simulated clients. -/
def Count.aim (n : Count) (q : ℕ) : ℕ := q + n.eval + 2 * n.session + n.close + n.finish

/-- Queries, reads, writes and measurements of a search after its start; upkeep needs none. Each stands
for up to 27 operations on lists and tables, which take time that grows with their lengths. -/
def Count.ops (n : Count) : ℕ :=
  5 * n.hash + 2 ^ 42 * n.key + 2 ^ 32 * n.eval + 2 ^ 31 * n.load + 2 ^ 9 * (n.value + n.check) +
    2 ^ 46 * (n.session + n.start) + 2 ^ 8 * (n.close + n.finish) + 2 ^ 9

/-- The distance in amplitude for `u` keys, when the two searches stop at one of `a` calls and at one of `e` requests and have
advantages `a₁` and `a₂`. The count `h` is for keys and guessed check inputs, `s` for extraction, and `T` bounds all calls. -/
noncomputable def Numbers.qaim (k : Numbers) (a₁ a₂ : ℝ≥0∞) (u e a h s T : ℕ) : ℝ≥0∞ :=
  2 * rt u * (a * rt (k.K * (a₁ + 2 / 2 ^ num(level))) + e * rt (k.K * a₂) +
    rt (k.K * (e * (h + e) / 2 ^ num(level))) + (a + e) * rekeying u h) + extracting s T

end Sylvanite.Final
