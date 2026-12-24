import MoulinHelped.Witness.Fast.ReadyPath
import MoulinHelped.Witness.Fast.ReadySetup
import MoulinHelped.Witness.Fast.ShortSigns
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon)

abbrev sizeD : Size := ⟨4, 0, 0, {1, 2}⟩

theorem tbD_eq {G : Setup} {key : KeyInfo} (h : key.committee = 0) : (tb key 4 : Task G) = .batch (G.members 0) key sizeD := by
  simp only [tb, h]

theorem duo0_tb_ok (key : KeyInfo) (h : key.committee = 0) : (Task.batch (duo0.members 0) key sizeD : Task duo0).Ok := by
  refine ⟨by show duo0.members 0 ⊆ duo0.members key.committee; rw [h], ?_, ?_, ?_⟩
  · show (duo0.members 0).Nonempty; rw [duo0_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show duo0.minBatch key.committee ≤ #(duo0.members 0) ∧ #({1, 2} : Finset ℕ) = duo0.threshold key.committee ∧
      ({1, 2} : Finset ℕ) ⊆ (duo0.members 0).image duo0.point
    rw [duo0_on0, h]; decide
  · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩

theorem duo0_hon_ne : (hon (Task.keygen 0 : Task duo0)).Nonempty := by
  rw [show hon (Task.keygen 0 : Task duo0) = univ from mk0D_hon]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩

theorem duo0_max : (hon (Task.keygen 0 : Task duo0)).max' duo0_hon_ne = ⟨2, by decide⟩ := by
  refine le_antisymm ?_ (le_max' _ _ (by rw [show hon (Task.keygen 0 : Task duo0) = univ from mk0D_hon]; exact mem_univ _))
  exact Fin.mk_le_mk.2 (Nat.le_of_lt_succ ((hon (Task.keygen 0 : Task duo0)).max' duo0_hon_ne).2)

theorem duo0_helper (key : KeyInfo) : (⟨2, by decide⟩ : Party duo0) ∉ (Task.batch (duo0.members 0) key sizeD : Task duo0).signers := by
  simp only [Task.signers, mem_filter, not_and]
  intro _; show ¬ ((2 : ℕ) + 1 ∈ ({1, 2} : Finset ℕ)); decide

theorem duo0_batch (hS : StartOfKeyed) (hB : BatchReadyC) :
    ∃ (key : KeyInfo) (z₁ : Play duo0) (c : ℕ) (r : Broadcast duo0) (p : Private duo0) (w : World duo0) (s : State duo0)
      (D : Transcript duo0) (said : Response duo0), key.committee = 0 ∧ Witness.Reached Chain.table z₁ ∧ Stored z₁ 0 key ∧
      Witness.Reached Chain.table (w, (s, false)) ∧ Stored (w, (s, false)) 0 key ∧
      (said, (w, (s, false))) ∈ (step Task.plan (at' Task.plan Chain.table) (.online (.next c r p)) z₁).support ∧
      D.task = .batch (duo0.members 0) key sizeD ∧ s.attemptsSpent = 0 ∧
      (∃ a pool, s.runs[c]? = some a ∧ a.party = (hon (Task.keygen 0 : Task duo0)).max' duo0_hon_ne ∧ a.transcript = D ∧
        a.result = some (some pool) ∧ (a.party ∉ (Task.batch (duo0.members 0) key sizeD : Task duo0).signers →
          said = .sent { sum := depositShare (.batch (duo0.members 0) key sizeD) a.party pool a.own.2 })) ∧
      ∀ j ∈ hon (Task.keygen 0 : Task duo0), ∃ (i : ℕ) (a : OnlineRun duo0) (pool : ReadyBatch), s.runs[i]? = some a ∧ a.party = j ∧
        a.transcript = D ∧ a.result = some (some pool) ∧ pool.key = key ∧ pool.image 0 ≠ none :=
  batch_after_key hS hB duo0_ok (by decide) (by decide) duo0_hon_ne (by rw [mk0D_hon]; decide) sizeD rfl rfl duo0_tb_ok

theorem ready_of (hS : StartOfKeyed) (hB : BatchReadyC) : Ready := by
  obtain ⟨key, z₁, c, r, p, w, s, D, said, hhome, hreach, hst₁, -, -, hstep, hD, -, ⟨a, pool, ha, hseat, hdg, hkept, hsaid⟩,
    hall⟩ := duo0_batch hS hB
  have htb : (tb key 4 : Task duo0) = .batch (duo0.members 0) key sizeD := tbD_eq hhome
  have hhelper : a.party ∉ (Task.batch (duo0.members 0) key sizeD : Task duo0).signers := by rw [hseat, duo0_max]; exact duo0_helper key
  refine ⟨duo0, Chain.table, z₁, (w, (s, false)), key, 4, c, r, p, a, pool, duo0_duo, rfl, hhome, hreach, hst₁,
    htb ▸ duo0_tb_ok key hhome, ?_, ha, by rw [hdg, hD, htb], by rw [htb]; exact hhelper, hkept, fun j => ?_⟩
  · rw [htb, ← hsaid hhelper]; exact hstep
  · obtain ⟨i, b, q, hb, hbj, hbd, hbk, -, -⟩ := hall j (by rw [mk0D_hon]; exact mem_univ _)
    exact ⟨b, List.mem_of_getElem? hb, hbj, by rw [hbd, hD, htb], q, hbk⟩

theorem duo_ready_false (hS : StartOfKeyed) (hB : BatchReadyC) : DuoReady false := by
  obtain ⟨key, -, -, -, -, w, s, D, -, hhome, -, -, hreach, hst, -, hD, hmet, -, hall⟩ := duo0_batch hS hB
  have htb : (tb key 4 : Task duo0) = .batch (duo0.members 0) key sizeD := tbD_eq hhome
  refine ⟨duo0, Chain.table, (w, (s, false)), key, 4, D, duo0_duo, hhome, rfl, hreach, hst, htb ▸ duo0_tb_ok key hhome,
    fun _ => rfl, by show s.attemptsSpent + 2 ≤ 32; omega, hD.trans htb.symm, fun j _ => ?_⟩
  obtain ⟨i, a, pool, ha, haj, had, hak, hpk, him⟩ := hall j (by rw [mk0D_hon]; exact mem_univ _)
  exact ⟨i, a, pool, ha, haj, had, hak, hpk, him⟩
end MoulinHelped.Fast.Witness
