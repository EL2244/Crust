import Refine.MoulinUnaided.Statement.Core
import Refine.MoulinUnaided.Proof.GaussTables
import Refine.MoulinCore.Proof.Gauss.ScanSmall
/-! # The two scans of moulin-core on tables of discrete Gaussians -/
noncomputable section
namespace Refine.MoulinUnaided
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_core moulin_core.gauss.scan

/-- Draw number t from a table of deviation s with K entries, on 16 bytes. -/
def tableDraw (s : ℝ) (K : ℕ) (f : Xof) (t : ℕ) : ℤ :=
  let x := ∑ i : Fin 16, (f (16 * t + i)).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < Moulin.Sampler.c s K 16 k}
  if x % 2 = 1 then -size else size
open Refine.Moulin in
theorem biased_draw {tab : ℕ → ℕ} {s : ℝ} {K : ℕ} (hK : K ≤ 155) (h : ∀ k, 1 ≤ k → tab k = Moulin.Sampler.c s K 16 k)
    (f : ℕ → Xof) (j t : ℕ) : (Scan.biasedOn tab (Scan.drawAt f j t) : ℤ) = tableDraw s K (f j) t + 256 ∧
      Scan.biasedOn tab (Scan.drawAt f j t) < 512 := by
  have x : Scan.drawAt f j t = ∑ i : Fin 16, (f j (16 * t + i)).val * 256 ^ i.val := sum_range _
  have size (x) : Scan.sizeOn tab x = #{k ∈ Icc 1 K | x / 2 < Moulin.Sampler.c s K 16 k} := by
    refine congrArg card (Finset.ext fun k => ?_)
    simp only [mem_filter, mem_Icc]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨⟨a.1, a.2.trans hK⟩, h k a.1 ▸ b⟩⟩
    rw [h k a.1] at b
    refine ⟨⟨a.1, not_lt.1 fun c => ?_⟩, b⟩
    rw [Moulin.Sampler.c, Icc_eq_empty c.not_ge, sum_empty] at b
    exact Nat.not_lt_zero _ b
  have le := Scan.sizeOn_le tab (Scan.drawAt f j t)
  simp only [tableDraw, ← x, ← size, Scan.biasedOn]
  split_ifs <;> omega
variable [X : moulin_unaided.Ext]
/-- Each scan gives, lane by lane, the draws of its table plus 256. -/
theorem core_scan_wide : ∃ At : Scan → (ℕ → Xof) → ℕ → Prop, (∀ f, Scan.new f ⦃ s => At s f.lanes 0 ⦄) ∧
    ∀ s f t, At s f t → Scan.next s ⦃ r => At r.2 f (t + 1) ∧
      ∀ j < 4, ((r.1.val[j]!).val % 512 : ℤ) = tableDraw 13.2 155 (f j) t + 256 ⦄ := by
  have tab (k) (hk : 1 ≤ k) : MoulinMajority.Run.gaTab k = Moulin.Sampler.c 13.2 155 16 k := by
    rw [← Tables.wide_eq k hk, show Tables.wide = MoulinMajority.Run.gaList by unfold Tables.wide gauss.tables.WIDE; decide +kernel]; rfl
  refine ⟨Refine.Moulin.Scan.At, Refine.Moulin.Scan.start_spec, fun s f t h => spec_mono (Refine.Moulin.Scan.next_spec s h) fun r hr =>
    ⟨hr.1, fun j hj => ?_⟩⟩
  obtain ⟨e, lt⟩ := biased_draw le_rfl tab f j t
  rw [hr.2 j hj, ← e]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)
theorem core_scan_small : ∃ At : SmallScan → (ℕ → Xof) → ℕ → Prop, (∀ f, SmallScan.new f ⦃ s => At s f.lanes 0 ⦄) ∧
    ∀ s f t, At s f t → SmallScan.next s ⦃ r => At r.2 f (t + 1) ∧
      ∀ j < 4, ((r.1.val[j]!).val : ℤ) = tableDraw 4.2 48 (f j) t + 256 ⦄ :=
  ⟨Refine.Moulin.Scan.SmallAt, Refine.Moulin.Scan.small_start_spec, fun s f t h => spec_mono (Refine.Moulin.Scan.small_next_spec s h) fun r hr =>
    ⟨hr.1, fun j hj => by rw [hr.2 j hj]; exact (biased_draw (by decide) Tables.small_eq f j t).1⟩⟩
end Refine.MoulinUnaided
