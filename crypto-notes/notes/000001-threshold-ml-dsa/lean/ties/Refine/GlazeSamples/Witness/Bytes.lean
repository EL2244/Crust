import Refine.GlazeSamples.Proof.Bytes
/-! # The premises on bytes can be met -/
noncomputable section
namespace Refine.GlazeSamples.Packed
open Aeneas Aeneas.Std Rust glaze_lasting_samples
open moulin_mpc.ring.int192 (I192)

/-- Some lists of one place meet the premises of commit and pack. The readers take one string and refuse strings with a further byte or bit. -/
theorem met : (∃ (own : List I192) (x : List moulin_core.field.Fp) (w : List (ZMod onP.p)), Bigs own [1] ∧ Hold own [1] ∧ List.Forall₂ IsP x w ∧ w.length = 1) ∧
    counters [2, 0] = [3] ∧ readCounters 2 [3] = some [2, 0] ∧ readCounters 2 [3, 0] = none ∧ readCounters 2 [19] = none ∧
    readSamples 59 1 [1, 0, 0, 0, 0, 0, 0, 4] = some [2 ^ 58 + 1] ∧ readSamples 59 1 [1, 0, 0, 0, 0, 0, 0, 8] = none := by
  have e : counters [2, 0] = [3] := by decide
  have two {b l} (h : Counted 2 b l) : ∃ s t, l = [s, t] ∧ (s + t + 9) / 8 = b.length ∧ number b = 2 ^ s - 1 + 2 ^ (s + 1) * (2 ^ t - 1) := by
    obtain ⟨h1, -, h3⟩ := h
    obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 h1
    obtain ⟨a, b⟩ := (Unary.counters_iff _ _).1 h3
    exact ⟨s, t, rfl, by rw [← a]; simp [span]; omega, by simpa [ones] using b⟩
  refine ⟨⟨[I192.ONE], [moulin_core.field.Fp.ZERO], [0], by simp [Bigs, MoulinUnaided.Ring.big_one], by simp [Hold, Bigs, MoulinUnaided.Ring.big_one],
    .cons (by simp [IsP, MoulinUnaided.Word, moulin_core.field.Fp.ZERO]) .nil, rfl⟩, e, e ▸ Unary.read_write [2, 0] (by simp), Unary.read_none fun l h => ?_,
    Unary.read_none fun l h => ?_, by decide, by decide⟩
  all_goals
    obtain ⟨s, t, -, a, b⟩ := two h
    simp only [List.length_cons, List.length_nil] at a
    have : s < 15 ∧ t < 15 := by omega
    obtain ⟨hs, ht⟩ := this
    interval_cases s <;> interval_cases t <;> first | omega | exact absurd b (by decide)

end Refine.GlazeSamples.Packed
