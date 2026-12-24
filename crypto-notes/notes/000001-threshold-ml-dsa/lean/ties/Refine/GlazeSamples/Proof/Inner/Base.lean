import Refine.GlazeSamples.Statement.Inner
import Refine.GlazeLasting.Proof.Ring.Math
import Rust.Std.Spec
/-! # Residues modulo the eight primes, side by side -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset

def P : Fin 8 → ℕ := ![134215681, 134212097, 134210561, 134203393, 134176769, 134175233, 134166017, 134163457]
/-- One residue for each prime. -/
abbrev W := (k : Fin 8) → ZMod (P k)
def rootOf : Fin 8 → ℕ := ![76110079, 117535966, 93480128, 28648184, 131177228, 131854654, 2309340, 81379892]
def rho : W := fun k => rootOf k
abbrev E := Std.Array U32 8#usize
abbrev Two := Std.Array U64 4#usize
abbrev Sums := Std.Array Two 2#usize
/-- Eight words below b p hold the residues. -/
def Eight (b : ℕ) (x : E) (f : W) : Prop := ∀ k : Fin 8, x.val[k.val]!.val < b * P k ∧ (x.val[k.val]!.val : ZMod (P k)) = f k
/-- Half k of four words, and sum k. -/
def half (y : Two) (k : ℕ) : ℕ := y.val[k / 2]!.val / 2 ^ (32 * (k % 2)) % 2 ^ 32
def cell (s : Sums) (k : ℕ) : ℕ := (s.val[k % 2]!).val[k / 2]!.val
def Paired (b : ℕ) (y : Two) (f : W) : Prop := ∀ k : Fin 8, half y k < b * P k ∧ (half y k : ZMod (P k)) = f k
def IsFactor (w : inner.primes.Factor) (u : W) : Prop := ∀ k : Fin 8, (w.val[0]!).val[k.val]!.val < P k ∧ ((w.val[0]!).val[k.val]!.val : ZMod (P k)) = u k ∧
  (w.val[1]!).val[k.val]!.val = (w.val[0]!).val[k.val]!.val * 2 ^ 32 / P k
/-- The product of the other primes, and the inverse of 256 times it. -/
def others (k : Fin 8) : ℕ := ∏ j ∈ univ.erase k, P j
def scale : W := fun k => ((256 * others k : ℕ) : ZMod (P k))⁻¹

/-- The values at the roots, and a table of batches, where f c i stands in lane group c of batch i. -/
def ntt (f : ℕ → W) (i : ℕ) : W := GlazeLasting.Ring.level rho f 8 1 i
def Batches (a : List inner.primes.Batch) (b : ℕ) (f : ℕ → ℕ → W) : Prop := a.length = 256 ∧ ∀ i < 256, ∀ c < 4, Eight b (a[i]!).val[c]! (f c i)
/-- Sums of n products. -/
def Tot (t : inner.primes.Totals) (n : ℕ) (S : ℕ → W) : Prop := ∀ c < 4, ∀ k : Fin 8, cell t.val[c]! k ≤ n * (18 * 2 ^ 54) ∧ (cell t.val[c]! k : ZMod (P k)) = S c k

theorem P_lt (k : Fin 8) : 2 ^ 26 < P k ∧ P k < 2 ^ 27 := by revert k; decide
theorem primes_at (k : Fin 8) : inner.primes.PRIMES.val[k.val]!.val = P k := by unfold inner.primes.PRIMES; revert k; decide
theorem degree_val : params.DEGREE.val = 256 := by unfold params.DEGREE; rfl
theorem batch_val : inner.BATCH.val = 4 := by unfold inner.BATCH; rfl
theorem Eight.mono {b b' x f} (h : Eight b x f) (e : b ≤ b') : Eight b' x f := fun k => ⟨(h k).1.trans_le (Nat.mul_le_mul_right _ e), (h k).2⟩
theorem Paired.mono {b b' x f} (h : Paired b x f) (e : b ≤ b') : Paired b' x f := fun k => ⟨(h k).1.trans_le (Nat.mul_le_mul_right _ e), (h k).2⟩

end Refine.GlazeSamples.Inner.Own
