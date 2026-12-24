import Refine.SeedEngine.Proof.Plan.Seals
import Refine.SeedEngine.Statement.Unsealing
import Refine.SeedEngine.Witness.Decide
import Refine.SeedEngine.Witness.Keys
import Refine.SeedEngine.Witness.Plans.Adder
/-! # A plan with guards, and sealed keys that match -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit

/-- The adder under three guards, with a seal on its first input. -/
def guarded : Plan := { adder with seals := some ⟨s 7, false, us [0], false⟩ }
/-- Three marks of zeros. -/
def hedge : sealed.Hedge := ⟨.repeat 32#usize 0#u8, v (List.replicate 3 (.repeat 64#usize 0#u8)), .repeat 64#usize 0#u8, 0#u64⟩
theorem sealed_keys (j : ℕ) : ∃ k : keys.Keys, j < 3 → Either k ∧ k.terms = guarded.terms ∧ k.me.val = j ∧ k.«name» = .repeat 64#usize 0#u8 ∧
    k.pairs = SeedEngine.Witness.zeroKeys 3 (by have := @usize_big; omega) ∧ k.«seal» = some hedge := by
  have V : Valid adder.terms := by decide +kernel
  by_cases hj : j < 3
  swap
  · exact (SeedEngine.Witness.fits _ V 0#usize (by decide +kernel)).imp fun _ _ c => absurd c hj
  obtain ⟨k, F, e1, e2⟩ := SeedEngine.Witness.fits _ V (u ⟨j, by omega⟩) hj
  have me : k.me.val = j := by rw [e2]; rfl
  refine ⟨{ k with
      «name» := .repeat 64#usize 0#u8, origin := .Run, salt := .repeat 64#usize 0#u8, «seal» := some hedge
      pairs := SeedEngine.Witness.zeroKeys 3 (by have := @usize_big; omega) }, fun _ => ⟨⟨⟨F.valid, F.me, by rw [e1]; rfl, ?_, F.sets, F.seeds, F.crews, F.covers, F.tag, by simp [NameFits, bytes]; rfl, rfl⟩,
    ?_, fun _ => ?_⟩, e1, me, rfl, rfl, rfl⟩⟩
  · simp only [me]; interval_cases j <;> rfl
  · rintro _ ⟨⟩; rfl
  · simp only [markOf, me]; interval_cases j <;> rfl
theorem sealedMet_holds : SealedMet := by
  choose k hk using sealed_keys
  have t : allTargets guarded = [0, 1, 2] := by decide +kernel
  have lt {j : ℕ} (h : j ∈ allTargets guarded) : j < 3 := by simp [t] at h; omega
  refine ⟨guarded, k, 1, by decide +kernel, by decide +kernel, fun j hj => ⟨(hk j (lt hj)).2.2.1, fun l hl _ => ?_⟩,
    fun j hj => ⟨(hk j (lt hj)).1, (hk j (lt hj)).2.1, ?_⟩, le_rfl, by decide +kernel, 2, by simp [t], ?_⟩
  · obtain ⟨-, -, -, a1, a2, a3⟩ := hk j (lt hj)
    obtain ⟨-, -, -, b1, b2, b3⟩ := hk l (lt hl)
    have := lt hj
    have := lt hl
    simp only [markOf, a1, a2, a3, b1, b2, b3, true_and]
    interval_cases j <;> interval_cases l <;> exact ⟨rfl, rfl⟩
  · exact ⟨by rw [(hk j (lt hj)).2.2.2.2.2]; rfl, rfl, by decide +kernel, nofun⟩
  · have m : 0 ∈ places guarded 1 := by decide +kernel
    have d : Sends (step guarded 0) 2 := by unfold Sends; decide +kernel
    rw [listers, Nat.testBit_and, Bool.and_eq_true, sealers, sendersAt_bit, sendersAt_bit]
    have a : Sealed guarded 0 := ⟨_, rfl, .inl (by decide +kernel)⟩
    have b : SendsLists (step guarded 0) := .inl ⟨u 2, by decide +kernel⟩
    exact ⟨⟨0, by simp [m, a], d⟩, 0, by simp [m, b], d⟩

end Refine.SeedEngine.Batch.Witness
