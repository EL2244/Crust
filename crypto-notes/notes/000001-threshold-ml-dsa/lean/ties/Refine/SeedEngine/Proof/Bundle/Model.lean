import Refine.SeedEngine.Statement.Bundle
import Refine.SeedEngine.Proof.Bundle.Weights
/-! # The covers of the model -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open Finset Classical

theorem among_inj {n A B : ℕ} (hA : A < 2 ^ n) (hB : B < 2 ^ n) (e : among n A = among n B) : A = B := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < n
  · simpa [among] using congrArg (fun s => decide (⟨i, c⟩ ∈ s)) e
  · have p : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hA.trans_le p), Nat.testBit_lt_two_pow (hB.trans_le p)]
theorem coversJoined_holds : CoversJoined := by
  intro k hk R _ π S x a v w j hx ha hj hw
  have word := fun B => ((slotsJoined_holds k.terms hk.valid).2.2.2 R π S x a hx ha).2 B j
  have len : k.crews.val.length = (coversOf k.terms k.me.val).length := by rw [← hk.crews, nats_length]
  have small : ∀ B ∈ covers k.terms, B < 2 ^ k.terms.n.val := fun B hB => List.mem_range.1 (List.mem_of_mem_filter hB)
  have nodup : (coversOf k.terms k.me.val).Nodup := (List.nodup_range.filter _).filter _
  rw [hk.crews, len] at hw ⊢
  have mem : ∀ b < (coversOf k.terms k.me.val).length, (coversOf k.terms k.me.val)[b]! ∈ covers k.terms ∧
      ((coversOf k.terms k.me.val)[b]!).testBit k.me.val := fun b hb => by
    rw [getElem!_pos (coversOf k.terms k.me.val) b hb]; exact List.mem_filter.1 (List.getElem_mem hb)
  rw [Slots.cover]
  refine sum_bij (fun b _ => among _ (coversOf k.terms k.me.val)[b]!) (fun b hb => ?_) (fun b hb c hc e => ?_) (fun B hB => ?_) fun b hb => ?_
  · obtain ⟨u, u'⟩ := mem b (mem_range.1 hb)
    simp only [mem_filter, List.mem_toFinset]
    exact ⟨List.mem_map_of_mem u, by simpa [among, hj] using u'⟩
  · have := among_inj (small _ (mem b (mem_range.1 hb)).1) (small _ (mem c (mem_range.1 hc)).1) e
    rw [getElem!_pos (coversOf k.terms k.me.val) b (mem_range.1 hb), getElem!_pos (coversOf k.terms k.me.val) c (mem_range.1 hc)] at this
    exact nodup.getElem_inj_iff.1 this
  · simp only [mem_filter, List.mem_toFinset] at hB
    obtain ⟨u, u'⟩ := hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 u
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (l := coversOf k.terms k.me.val) (List.mem_filter.2 ⟨hA, by simpa [among, hj] using u'⟩)
    exact ⟨b, mem_range.2 hb, by rw [getElem!_pos (coversOf k.terms k.me.val) b hb]⟩
  · rw [hw b (mem_range.1 hb), ← word, hj]

end Refine.SeedEngine.Batch.Proof
