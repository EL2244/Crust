import MoulinHelped.Witness.Fast.DuoSetup
import MoulinHelped.Witness.Fast.Ready
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon)

theorem duoC_tb_ok (key : KeyInfo) (h : key.committee = 0) : (Task.batch (duoC.members 0) key sizeD : Task duoC).Ok := by
  refine ⟨by show duoC.members 0 ⊆ duoC.members key.committee; rw [h], ?_, ?_, ?_⟩
  · show (duoC.members 0).Nonempty; rw [duoC_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show duoC.minBatch key.committee ≤ #(duoC.members 0) ∧ #({1, 2} : Finset ℕ) = duoC.threshold key.committee ∧
      ({1, 2} : Finset ℕ) ⊆ (duoC.members 0).image duoC.point
    rw [duoC_on0, h]; decide
  · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩

theorem duoC_hon_ne : (hon (Task.keygen 0 : Task duoC)).Nonempty := by
  rw [show hon (Task.keygen 0 : Task duoC) = _ from mkC_hon]; exact ⟨_, mem_insert_self _ _⟩

theorem duo_ready_true (hS : StartOfKeyed) (hB : BatchReadyC) : DuoReady true := by
  obtain ⟨key, -, -, -, -, w, s, D, -, hhome, -, -, hreach, hst, -, hD, hmet, -, hall⟩ :=
    batch_after_key hS hB duoC_ok (by decide) (by decide) duoC_hon_ne (by rw [mkC_hon]; decide) sizeD rfl rfl duoC_tb_ok
  have htb : (tb key 4 : Task duoC) = .batch (duoC.members 0) key sizeD := tbD_eq hhome
  refine ⟨duoC, Chain.table, (w, (s, false)), key, 4, D, duoC_duo, hhome, ?_, hreach, hst, htb ▸ duoC_tb_ok key hhome,
    fun _ => rfl, by show s.attemptsSpent + 2 ≤ 32; omega, hD.trans htb.symm, fun j hj => ?_⟩
  · show #duoC.corrupt = 1 ∧ duoC.corrupt ⊆ (tb key 4 : Task duoC).signers
    rw [htb, duoC_C]
    refine ⟨rfl, fun j hj => ?_⟩
    rw [mem_singleton.1 hj]
    simp only [Task.signers, mem_filter]
    exact ⟨by rw [duoC_on0]; exact mem_univ _, show (0 : ℕ) + 1 ∈ ({1, 2} : Finset ℕ) by decide⟩
  · have hj' : j ∈ hon (Task.keygen 0 : Task duoC) := by
      obtain ⟨hk, hc⟩ := mem_sdiff.1 hj
      rw [htb] at hk
      exact mem_sdiff.2 ⟨Task.keepers_old (Task.batch (duoC.members 0) key sizeD) hk, hc⟩
    obtain ⟨i, a, pool, ha, haj, had, hak, hpk, him⟩ := hall j hj'
    exact ⟨i, a, pool, ha, haj, had, hak, hpk, him⟩
end MoulinHelped.Fast.Witness
