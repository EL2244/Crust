import Refine.GyreHelped.Statement.HandOff
/-! # The bound on the level: the rules of a hand-off can be met, and at the edge only by all helpers -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Common

/-- The numbers below `n` as values. -/
def upTo (n : ℕ) : List Fq := (List.range n).map (↑)
theorem upTo_val {n : ℕ} (h : n ≤ 1024) {x : Fq} (hx : x ∈ upTo n) : x.val < n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hi
  rwa [ZMod.val_cast_of_lt (by unfold q; omega)]
theorem upTo_nodup {n : ℕ} (h : n ≤ 1024) : (upTo n).Nodup := by
  refine List.nodup_range.map_on fun i hi j hj e => ?_
  have := List.mem_range.1 hi
  have := List.mem_range.1 hj
  have e := congrArg ZMod.val e
  rwa [ZMod.val_cast_of_lt (by unfold q; omega), ZMod.val_cast_of_lt (by unfold q; omega)] at e

/-- In each setting some request fits a message and keeps the rules: all helpers send. -/
theorem rules_met (P : Setting) : ∃ r : Request, r.Fits ∧ r.Rules P ∧ r.senders.length = P.m := by
  have h1 := P.signers
  have h2 := P.helpers
  have len (n : ℕ) : (upTo n).length = n := by simp [upTo]
  refine ⟨⟨[0], upTo P.T, List.replicate P.T (List.replicate 64 0), P.level, upTo P.m⟩, ?_, ?_, len _⟩
  · refine ⟨by simp, by rw [len]; omega, by rw [len]; omega, by show P.level ≤ _; omega, by simp [len], fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx, List.length_replicate]
  · refine ⟨by simp, by simp, len _, upTo_nodup (by omega), fun j hj => (upTo_val (by omega) hj).trans_le h1.2.1, by simp [len], rfl,
      upTo_nodup (by omega), fun a ha => upTo_val (by omega) ha, ?_, ?_⟩ <;> simp only [len] <;> omega

/-- At the edge of the bound, each request that keeps the rules names at least `m` senders (the rules make them distinct helpers). -/
theorem all_needed (P : Setting) (h : 2 * P.h + P.k + P.level - 1 = P.m) (r : Request) (hr : r.Rules P) : P.m ≤ r.senders.length := by
  have := P.helpers
  have := hr.2.2.2.2.2.2.2.2.2.1
  omega
end Refine.GyreHelped.Witness
