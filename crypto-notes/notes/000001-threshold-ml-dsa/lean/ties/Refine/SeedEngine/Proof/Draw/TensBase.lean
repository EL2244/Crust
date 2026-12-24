import Refine.SeedEngine.Proof.Draw.SinkBits
import Refine.SeedEngine.Statement.ShortRing
/-! # Terms for the proof on strings of ten bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The sums have room for len groups. -/
def Room (s : draw.tens.Sums) (len : ℕ) : Prop := s.both.val.length = len ∧ s.third.val.length = len
/-- The sums s' are s with d n added for string number n, modulo 2^32. -/
def Adds (s s' : draw.tens.Sums) (len : ℕ) (d : ℕ → ZMod (2 ^ 32)) : Prop := Room s' len ∧ ∀ g < len,
  ((s'.both.val[g]!).val : ZMod (2 ^ 32)) = (s.both.val[g]!).val + d (3 * g) + 2 ^ 16 * d (3 * g + 1) ∧
  ((s'.third.val[g]!).val : ZMod (2 ^ 32)) = (s.third.val[g]!).val + d (3 * g + 2)

theorem Adds.trans {s s' s'' len d d' e} (h : Adds s s' len d) (h' : Adds s' s'' len d') (he : ∀ n < 3 * len, e n = d n + d' n) :
    Adds s s'' len e := ⟨h'.1, fun g hg => ⟨by
      rw [(h'.2 g hg).1, (h.2 g hg).1, he _ (by omega), he _ (by omega)]; ring, by
      rw [(h'.2 g hg).2, (h.2 g hg).2, he _ (by omega)]; ring⟩⟩
theorem Adds.congr {s s' len d e} (h : Adds s s' len d) (he : ∀ n < 3 * len, e n = d n) : Adds s s' len e :=
  ⟨h.1, fun g hg => by rw [he _ (by omega), he _ (by omega), he _ (by omega)]; exact h.2 g hg⟩
theorem ten_lt (t : Tape) (s : ℕ) : ten t s < 2 ^ 10 := Nat.mod_lt _ (by norm_num)
theorem spare_lt (aes form κ s) : spare aes form κ true s < 1021 := by
  unfold spare
  cases h : firstGood true (spares aes form κ true s) with
  | none => decide
  | some x => simpa using List.find?_some h
theorem shortAt_lt (aes form κ s) : shortAt aes form κ s < 1021 := by
  unfold shortAt
  split
  · assumption
  · exact spare_lt ..

end Refine.SeedEngine.Batch.Proof.Draw.Tens
