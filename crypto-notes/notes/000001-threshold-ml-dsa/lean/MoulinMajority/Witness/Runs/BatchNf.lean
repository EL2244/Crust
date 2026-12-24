import MoulinMajority.Proof.AlgShift
import MoulinMajority.Proof.Programs.All
import MoulinMajority.Witness.Runs.BatchNfRun
import MoulinMajority.Witness.Runs.Load2
import MoulinMajority.Witness.Runs.ReadyEarly
import MoulinMajority.Witness.Runs.RestFits
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem batch_nofail' : ∀ (g : Oracles) (key : KeyInfo) (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)),
    Path Task.plan g Play.init xs (w', (sM, false)) → BatchBase (w', (sM, false)) key →
    ∀ (T' : Table (trio 1)) (δ' : Row → ℕ → Pair) (N' : ℕ) (κ' : Party (trio 1) → PrepResult (trio 1)),
    BatchEarly key T' δ' batchReplies N' κ' → ∀ n ≤ 2, ∀ j,
      lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
        (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) n j ≠ .fail := by
  intro g key xs w' sM _ hbase T' δ' N' κ' hbe n hn j
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨F, K, hFK, -⟩ := batchQ_shape (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j
    rw [lq_zero_of_fly g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) hFK]
    intro h; cases h
  · obtain ⟨A, hone⟩ := load_one planned g key w' sM hbase T' δ' N' κ' hbe
    obtain ⟨c, k, -, -, h1, -⟩ := hone j
    rw [h1]; intro h; cases h
  · exact load_two planned g key w' sM hbase T' δ' N' κ' hbe j

theorem key_fits (_hP : Pins) {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) :
    ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), Path Task.plan g Play.init xs (w', (sM, false)) ∧
      w'.runs.length = 3 ∧ (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j, (j, key) ∈ sM.reports) ∧ BatchBase (w', (sM, false)) key := by
  obtain ⟨xs, w', sM, hp, h⟩ := key_fits' he hl
  exact ⟨xs, w', sM, hp.1, h⟩

theorem ready_of_fits (hP : Pins) {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key)
    (hb : ∀ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), Path Task.plan g Play.init xs (w', (sM, false)) →
      BatchBase (w', (sM, false)) key →
      ∃ T' δ' r' N' κ' M', BatchEarly key T' δ' r' N' κ' ∧ BatchLate g key T' δ' r' N' κ' w'.committed sM M') : Ready := by
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, -, hfit⟩ := key_fits hP he hl
  obtain ⟨T', δ', r', N', κ', M', hbe, hbl⟩ := hb xs w' sM hp hfit
  have hkey : key.committee = 0 := hl.home
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  have hold : (tb key).parties = univ := rfl
  have hcard : #(tb key).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have hok : (tb key).Ok := by
    refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩, ?_, ?_⟩
    · show (trio 1).threshold key.committee ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; rfl
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have hN : N' - 1 + 1 = N' := by have := hbe.long; omega
  have htakes : ∀ j ∈ (tb key).parties, (later (trio 1) g).takes (tb key) j (sM, false) = true := by
    intro j _
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨show j ∈ (trio 1).members 0 by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    simp only [later, State.share, Task.parties, mem_univ, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hun : w'.tables.lookup (rid₀ (tb key) T' δ' r') = none := by
    apply lookup_none
    intro q hq hqe
    obtain ⟨a, ha, hrid⟩ := tables_runs hp q.1 (List.mem_map_of_mem hq)
    have ht := (hruns a ha).1
    rw [hqe] at hrid
    simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
    obtain ⟨_, _, hrid⟩ := hrid
    have := congrArg (·.1) hrid
    simp [rid₀, ht] at this
  have hen := enters_batch g T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM (fun _ => rfl)
    (univ.sort (· ≤ ·)) sM rfl
  obtain ⟨ys, w₂, hp₂, -, hlen₂, -⟩ := early_path g (tb key) T' δ' r' hP hbe.dith (by rfl) hok hbe.long hbe.calm κ'
    (fun j _ => hbe.done j) w' sM false _ htakes (by rw [hlen, hcard]; simp [trio])
    (fun j _ _ => by
      have : w'.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tb key).cap.1) = 0 := by
        rw [List.countP_eq_zero]; intro a ha; simp [(hruns a ha).1, Task.cap]
      rw [this]; simp [Task.cap, trio])
    (fun b hb => (hruns b hb).2) hun
    (fun j _ => by
      refine ⟨?_, fun j' i h => ?_⟩
      · rw [(hbe.nonce j).1]; congr 1
        simp only [numbered, hlen, hold]
        rw [Fin.sort_univ, List.idxOf_finRange]
      · have := (hbe.nonce j).2 j' i h; rw [hlen, hcard]; omega)
    (by rw [hold]; exact hen)
  obtain ⟨hr1, -, hruns1, htags1, hnew1⟩ := enterAll_facts T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM (univ.sort (· ≤ ·)) sM rfl
  have hdg : ∀ j, (entryAt (tb key) T' δ' r' w'.committed (N' - 1) j (κ' j)).transcript = D (tb key) T' δ' r' N' := by
    intro j; simp only [entryAt, hN]; exact Transcript.after_plain rfl
  have hq0 : ∀ j, lq g (tb key) univ (keepB T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j) 0 j = batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j ∧
      (lateAt g (tb key) univ (keepB T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -⟩ := batchQ_fly (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j
    simp only [lq, lateAt, hf]; exact ⟨rfl, rfl⟩
  have hs0 : LHalf g (tb key) univ (keepB T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => (entryAt (tb key) T' δ' r' w'.committed (N' - 1) j (κ' j)).runNo) (D (tb key) T' δ' r' N')
      (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j) (fun j => sM.runs.length + j.val) 0 ∅
      (enterAll T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM (univ.sort (· ≤ ·)) sM) := by
    refine ⟨fun j _ => ?_, fun i _ m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
    · have hfin : (List.finRange (trio 1).n)[j.val]? = some j := by simp
      simp only [notMem_empty, if_false]
      rw [hruns1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, Fin.sort_univ, hfin]
      simp only [Option.map_some, lrun, (hq0 j).1, hdg]; rfl
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).1] at hf
      apply hnew1 i (by simp)
      simp only [batchTags, hdg, hf, if_pos hie]
      exact List.mem_singleton_self _
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hq0 i).2] at h; simp at h
  obtain ⟨zs, sF, hp₃, hsF⟩ := late_rounds g δ' (tb key) univ (keepB T' δ' r' univ key 4 w'.committed (N' - 1) κ' sM)
    (fun j => (entryAt (tb key) T' δ' r' w'.committed (N' - 1) j (κ' j)).runNo) (D (tb key) T' δ' r' N')
    (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j) T' hP hbe.dith (by rfl)
    (fun j => sM.runs.length + j.val) (fun a _ b _ h => Fin.ext (by simpa using h)) hbl.calm w₂ false M' 0 _ (by omega) hs0
  have hpath := Path.append g hp₂ hp₃
  refine ⟨trio 1, g, (w₂, (sF, false)), key, univ, 4, trio_ok 1, rfl, ⟨xs ++ (ys ++ zs), Path.append g hp hpath⟩, ?_, hok,
    fun j _ => ?_⟩
  · rw [hkey]; intro j hj
    obtain ⟨v, hv⟩ := hst j hj
    exact ⟨v, recs_path g hpath _ hv⟩
  · have hj := hsF.runs j (mem_univ _)
    simp only [notMem_empty, if_false, zero_add] at hj
    obtain ⟨p, hpd⟩ := hbl.ends j
    obtain ⟨hseat, -, hdgl⟩ := lrun_seat g (tb key) univ _ _ _ _ M' j
    refine ⟨_, List.mem_of_getElem? hj, hseat, ?_, _, lrun_done hpd⟩
    rw [hdgl, Dl_t]; rfl

theorem ready_values_of_fits (planned : Planned) (hS : Shifts)
    (hk : ∃ (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
      (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (M : ℕ) (key : KeyInfo),
      KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key)
    (hnf : ∀ (g : Oracles) (key : KeyInfo) (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)),
      Path Task.plan g Play.init xs (w', (sM, false)) → BatchBase (w', (sM, false)) key →
      ∀ (T' : Table (trio 1)) (δ' : Row → ℕ → Pair) (N' : ℕ) (κ' : Party (trio 1) → PrepResult (trio 1)),
      BatchEarly key T' δ' batchReplies N' κ' → ∀ n ≤ 2, ∀ j,
        lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
          (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) n j ≠ .fail) :
    ∃ (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
      (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (M : ℕ) (key : KeyInfo),
      KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key ∧
      ∀ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), Path Task.plan g Play.init xs (w', (sM, false)) →
        BatchBase (w', (sM, false)) key →
        ∃ T' δ' r' N' κ' M', BatchEarly key T' δ' r' N' κ' ∧ BatchLate g key T' δ' r' N' κ' w'.committed sM M' := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, he, hl⟩ := hk
  refine ⟨g, T, δ, r, N, κ, wd, M, key, he, hl, fun xs w' sM hp hfit => ?_⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ' : Row → ℕ → Pair, ∀ row : Row, δ' row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support :=
    ⟨fun row => (PMF.support_nonempty _).some, fun row => (PMF.support_nonempty _).some_mem⟩
  obtain ⟨T', hb⟩ := batch_values hS key hl.home (planned (trio 1) (trio_ok 1) (tb key) (tb_ok key hl.home) rfl) δ'
  have hnonce : ∀ j, (batchReplies 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (batchReplies 0).nonces j' = .inl i → i < 6 := by
    intro j
    refine ⟨rfl, fun j' i h => ?_⟩
    simp only [batchReplies, if_true, Sum.inl.injEq] at h
    have := j'.2; simp [trio] at this; omega
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  obtain ⟨N', κ', hbe⟩ := BatchEarly.of planned hl.home hδ' hnonce haud hb
  exact ⟨T', δ', batchReplies, N', κ', 2, hbe, batch_late_of (hnf g key xs w' sM hp hfit T' δ' N' κ' hbe)⟩

theorem ready_fits (hk : ∃ (g : Oracles) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
      (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (M : ℕ) (key : KeyInfo),
      KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key) : Ready := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, he, hl, hb⟩ := ready_values_of_fits planned shifts hk batch_nofail'
  exact ready_of_fits pins he hl hb
end MoulinMajority.Witness
