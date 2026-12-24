import MoulinHelped.Proof.Invariants.Set
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Witness.Fast.VerZero
import MoulinHelped.Witness.Runs.MoreSigReady
import MoulinHelped.Witness.Runs.MoreZero
import MoulinHelped.Witness.Runs.RestKey
open Moulin.Engine Moulin.Proof MoulinMajority MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem key_fits_from {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) :
    ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), PathN g Play.init xs (w', (sM, false)) ∧ w'.runs.length = 3 ∧
      (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j, (j, key) ∈ sM.reports) ∧ BatchBase (w', (sM, false)) key ∧ ∀ x ∈ sM.stored, x.2.2 =
        shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd x.1) := by
  have hold : (Task.keygen 0 : Task (trio 1)).parties = univ := trio_on_zero
  have hcard : #(Task.keygen 0 : Task (trio 1)).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_list g T δ r (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', hp, hw', hlen, hpass⟩ := early_pathN g (.keygen 0) T δ r pins he.dith (by rfl) mk0_ok he.long he.calm κ
    (fun j _ => he.done j) World.empty GameState.init.2 false _ (fun j _ => rfl) (by rw [hcard]; simp [trio, World.empty])
    (fun j _ _ => by simp [World.empty, Task.cap, trio]) (by simp [World.empty]) (by simp [World.empty])
    (fun j _ => by
      refine ⟨?_, fun j' i h => ?_⟩
      · rw [(he.nonce j).1]; congr 1
        simp only [numbered, World.empty, List.length_nil, zero_add, hold]
        rw [Fin.sort_univ]; exact (List.idxOf_finRange j).symm
      · have := (he.nonce j).2 j' i h; rw [hcard]; simp [World.empty]; omega)
    (by rw [hold]; exact hen)
  have hs0 := lhalf_zero g T δ r N κ wd { GameState.init.2 with runs := GameState.init.2.runs ++ ((univ.sort (· ≤ ·)).map fun j =>
    keyRun0 (.keygen 0) (D (.keygen 0) T δ r N) ((entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepK])
  obtain ⟨ys, sM, hp', hsM, hfrom⟩ := late_roundsF g (.keygen 0) univ (keepK T δ r N κ wd) (fun _ => 0) (D (.keygen 0) T δ r N)
    (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) (by rfl) (fun j => j.val) Fin.val_injective.injOn hl.calm w' false
    M 0 _ (by omega) hs0 (fun x hx => absurd hx List.not_mem_nil)
  have hst : Stored (w', (sM, false)) 0 key := fun j _ => by
    obtain ⟨m, hm, sh, hst⟩ := hl.store j
    exact ⟨_, hsM.recs j (mem_univ _) m (by simpa using hm) key sh hst⟩
  refine ⟨xs ++ ys, w', sM, PathN.append g hp hp', by rw [hlen, hcard]; rfl, fun a ha => ?_, hst, fun j => ?_,
    ⟨hl.home, ?_, hst, fun y hy => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    have hi3 : i < 3 := by rw [hlen, hcard] at hi; simpa [World.empty] using hi
    have hr := hw'.runs ⟨i, by simp [trio]; omega⟩ (by rw [hold]; exact mem_univ _)
    have hc : numbered (Task.keygen 0 : Task (trio 1)) (World.empty : World (trio 1)).runs.length ⟨i, by simp [trio]; omega⟩ = i := by
      simp only [numbered, World.empty, List.length_nil, zero_add, hold]
      rw [Fin.sort_univ, List.idxOf_finRange]
    rw [hc, List.getElem?_eq_getElem hi, hai] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨by rw [runAt_dg]; rfl, hw'.named _ ha⟩
  · obtain ⟨m, hm, hre⟩ := hl.report j
    exact hsM.reports j (mem_univ _) m (by simpa using hm) key hre
  · obtain ⟨K, Mb, Gd, hK, hM, hG⟩ := keepK_lines he wd
    obtain ⟨c, hc⟩ := share_line (keepK T δ r N κ wd)
      (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) hK hM hG
    refine ⟨c, fun j _ v hv => ?_⟩
    obtain ⟨m, sh, hm, hv'⟩ := hfrom _ hv
    rw [← hc j, ← store_share g _ _ _ _ hm]
    exact hv'
  · change y ∈ w'.committed at hy
    rw [hpass] at hy
    simp [passedAfter, World.empty] at hy
    rw [hy]
  · obtain ⟨m, sh, hm, e⟩ := hfrom x hx
    rw [e, store_share g _ _ _ _ hm]

theorem key_zero_tags (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ r N κ wd key, KeyEarly T δ r N κ ∧
    KeyLate g T δ r N κ wd 9 key ∧ key.t = 0 ∧ ∃ c : ℕ → Vals, (MoulinMajority.cut (2944, 1280) (c 0) = 0 ∧ TrueTags (c 0)) ∧ ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd)
      (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j) = curve 1 c ((trio 1).point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts sg0 sg0_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1)
  have hold : mk0.parties = univ := trio_on_zero
  have hz : ZeroKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) := Witness.zero_out _ mk0 0 _ _ ⟨0, by decide⟩ κ _ _ (trio_ok 1) rfl mk0_ok
    (agree_ownOf mk0 T (dithOf mk0 δ)) (replies_true mk0 (own' mk0 T δ) keyR fun _ => ⟨rfl, empty_subset _⟩) (he.done _) hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j
  have ne : (univ : Finset (Party (trio 1))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  have hnf := (late_goes _ g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ne hA hz).nofail
  obtain ⟨key, hhome, -, hT0, hst, hrep⟩ := store_T g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl ne hA hz
  obtain ⟨c, hc0, ht, hc⟩ := share_zero g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl hz
  exact ⟨T, δ, keyR, N, _, _, key, he, key_late_of' (fun _ => wide_zero _) hnf (fun j => ⟨8, by omega, _, hst j⟩)
    (fun j => ⟨9, le_rfl, hrep j⟩) hhome, hT0, c, ⟨hc0, ht⟩, fun j => hc j (by rw [hold]; exact mem_univ _)⟩
theorem key_zero_at (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ r N κ wd key, KeyEarly T δ r N κ ∧
    KeyLate g T δ r N κ wd 9 key ∧ key.t = 0 ∧ ∃ c : ℕ → Vals, MoulinMajority.cut (2944, 1280) (c 0) = 0 ∧ ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd)
      (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j) = curve 1 c ((trio 1).point j) :=
  let ⟨T, δ, r, N, κ, wd, key, a, b, c, x, d, e⟩ := key_zero_tags g hA; ⟨T, δ, r, N, κ, wd, key, a, b, c, x, d.1, e⟩

theorem tail_d (g : Oracles) (t : Task G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp))
    (l : Party G → Vals) (F : (ℕ → Vals) → Vals × Vals) {p : ReadyBatch}
    (h : (servedLog g (some <$> ((fitted t.parties t.f l >>= fun c => pure (F c)) >>= loadTail t key word told))).2 =
      .done (some p)) : p.maskedKey = fun k => ((F ((fit G.point t.parties t.f l).getD 0)).1 k).1 := by
  cases hf : fit G.point t.parties t.f l with
  | none => simp only [fitted, hf, Option.elim] at h; cases h
  | some c => rw [fitted_some hf] at h; cases h; rfl
theorem pool_d (g : Oracles) {key : KeyInfo} {w' : World (trio 1)} {sM : State (trio 1)}
    (hbase : BatchBase (w', (sM, false)) key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') (i j : Party (trio 1)) {p p' : ReadyBatch}
    (hp : lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2 i = .done (some p))
    (hp' : lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2 j = .done (some p')) : p.maskedKey = p'.maskedKey := by
  obtain ⟨A, hone⟩ := load_one planned g key w' sM hbase T' δ' N' κ' hbe
  have ns : ¬ lateSpread univ (lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 1) := by
    rintro ⟨l, -, f, k, e, s⟩
    obtain ⟨c, k', -, -, h1, -⟩ := hone l
    cases e.symm.trans h1; cases s
  obtain ⟨c, k, -, -, h1, hk⟩ := hone i
  obtain ⟨c', k', -, -, h1', hk'⟩ := hone j
  rw [lq_succ_of_fly g _ _ _ _ h1, hk] at hp
  rw [lq_succ_of_fly g _ _ _ _ h1', hk'] at hp'
  rw [tail_d g _ key _ _ _ _ hp, tail_d g _ key _ _ _ _ hp', lateGot, lateGot, if_neg ns, if_neg ns]

theorem ready_full {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') :
    ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
      (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ z.2.1.sessions = [] ∧
      (D (tb key) T' δ' batchReplies N').past <:+ D₀.past ∧ (∀ j, runAt (tb key) T' δ' batchReplies N' j ∈ z.1.runs) ∧
      z.1.tables.lookup (rid₀ (tb key) T' δ' batchReplies) = some T' ∧
      (∃ no, (∀ j, (own j).1 = no) ∧ (z.1.committed.map (·.1))[no]? = some (rid₀ (tb key) T' δ' batchReplies)) ∧
      (∀ i j, (κ' i).revealed = (κ' j).revealed → (p i).image = (p j).image) ∧ (∀ i j, (p i).maskedKey = (p j).maskedKey) ∧
      (∀ j, (own j).2 .key = MoulinMajority.cut (2944, 1280) (shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j))) ∧ ∀ j, (p j).A = g (Ora.a key.rho) ∧ ∀ τ,
      (own j).2 (.nonce τ) = (κ' j).out j (own' (tb key) T' δ' j) (.nonce τ) ∧
      (own j).2 (.noise τ) = (κ' j).out j (own' (tb key) T' δ' j) (.noise τ) ∧
      (own j).2 (.cross τ) = (κ' j).out j (own' (tb key) T' δ' j) (.cross τ) ∧
      (((κ' j).revealed τ).isSome → (p j).image τ ≠ none) := by
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, hrep, hfit, hfrom⟩ := key_fits_from he hl
  have hbl := batch_late_of (batch_nofail' g key xs w' sM hp.1 hfit T' δ' N' κ' hbe)
  have hkey : key.committee = 0 := hl.home
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  have hold : (tb key).parties = univ := rfl
  have hcard : #(tb key).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have hok : (tb key).Ok := by
    refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩, ?_, ?_⟩
    · exact tb_enough key
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have hN : N' - 1 + 1 = N' := by have := hbe.long; omega
  have htakes : ∀ j ∈ (tb key).parties, (later (trio 1) g).takes (tb key) j (sM, false) = true := by
    intro j _
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨show j ∈ (trio 1).members 0 by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    simp only [later, State.share, Task.parties, mem_univ, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hun : w'.tables.lookup (rid₀ (tb key) T' δ' batchReplies) = none := by
    apply lookup_none
    intro q hq hqe
    obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 q.1 (List.mem_map_of_mem hq)
    have ht := (hruns a ha).1
    rw [hqe] at hrid
    simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
    obtain ⟨_, _, hrid⟩ := hrid
    have := congrArg (·.1) hrid
    simp [rid₀, ht] at this
  have hen := enters_batch g T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM (fun _ => rfl)
    (univ.sort (· ≤ ·)) sM rfl
  obtain ⟨ys, w₂, hp₂, hw₂, hlen₂, hpass⟩ := early_pathN g (tb key) T' δ' batchReplies pins hbe.dith (by rfl) hok hbe.long hbe.calm κ'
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
  obtain ⟨hr1, -, hruns1, htags1, hnew1⟩ := enterAll_facts T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM (univ.sort (· ≤ ·)) sM rfl
  have hdg : ∀ j, (entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).transcript = D (tb key) T' δ' batchReplies N' := by
    intro j; simp only [entryAt, hN]; exact Transcript.after_plain rfl
  have hq0 : ∀ j, lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0 j = batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j ∧
      (lateAt g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -⟩ := batchQ_fly (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j
    simp only [lq, lateAt, hf]; exact ⟨rfl, rfl⟩
  have hs0 : LHalf g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => (entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).runNo) (D (tb key) T' δ' batchReplies N')
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) (fun j => sM.runs.length + j.val) 0 ∅
      (enterAll T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM (univ.sort (· ≤ ·)) sM) := by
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
  obtain ⟨zs, sF, hp₃, hsF⟩ := late_roundsN g δ' (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
    (fun j => (entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).runNo) (D (tb key) T' δ' batchReplies N')
    (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) T' pins hbe.dith (by rfl)
    (fun j => sM.runs.length + j.val) (fun a _ b _ h => Fin.ext (by simpa using h)) hbl.calm w₂ false 2 0 _ (by omega) hs0
  have hpath := PathN.append g hp₂ hp₃
  have hall := PathN.append g hp hpath
  choose p hpd using hbl.ends
  refine ⟨(w₂, (sF, false)), fun j => sM.runs.length + j.val,
    fun j => ((entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).runNo, update (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM j) .part
      (depositShare (D (tb key) T' δ' batchReplies N').task j (p j) (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM j))), p,
    Dl g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM) (D (tb key) T' δ' batchReplies N')
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2,
    ⟨⟨_, hall.1⟩, hkey, ?_, ?_, ?_, fun j => ?_, fun j => pool_key g key _ _ _ _ _ _ _ _ j _ (hpd j), ?_,
      fun a b h => Fin.ext (by simpa using h)⟩,
    waves_pathN (trio_ok 1) hall (inv_reached (g := g) (trio_ok 1) ⟨[], .nil _⟩), Dl_suffix g _ _ _ _ _ 2, fun j => ?_,
    hw₂.table (.inl (by have := hbe.long; omega)), ⟨_, fun _ => rfl, by
      rw [hpass]
      refine List.getElem?_idxOf ?_
      unfold passedAfter; split_ifs with h
      exacts [lookup_isSome_iff.1 h, by simp]⟩,
    fun i j h => by rw [pool_image g hfit hbe i (hpd i), pool_image g hfit hbe j (hpd j), h],
    fun i j => pool_d g hfit hbe i j (hpd i) (hpd j), fun j => ?_, fun j => ?_⟩
  · intro j hj
    obtain ⟨v, hv⟩ := hst j hj
    exact ⟨v, recs_path g hpath.1 _ hv⟩
  · exact ⟨⟨0, by simp [trio]⟩, reports_path hpath.1 _ (hrep _)⟩
  · rw [hall.met]; rfl
  · have hj := hsF.runs j (mem_univ _)
    simp only [notMem_empty, if_false, zero_add] at hj
    obtain ⟨hseat, -, hdgl⟩ := lrun_seat g (tb key) univ _ _ _ _ 2 j
    exact ⟨_, hj, hseat, hdgl, lrun_ready (fun n hn => by obtain ⟨f, k, hf, -⟩ := hbl.calm.fly n hn j (mem_univ _); exact ⟨f, k, hf⟩) (hpd j),
      lrun_done (hpd j)⟩
  · rw [Dl_t]; rfl
  · have hj := hw₂.runs j (mem_univ _)
    rw [if_pos (show j ∈ (tb key).parties from mem_univ _), hN] at hj
    exact List.mem_of_getElem? hj
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (htakes j (mem_univ _))
    have hy' : sM.share (.batch univ key 4) j = some y := hy
    refine (Function.update_of_ne (show Output.key ≠ Output.part by intro h; cases h) _ _).trans ?_
    rw [keepB, update_self, hy', Option.getD_some]
    simp only [State.share, Task.parties, mem_univ, if_true, Option.map_eq_some_iff] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    have e : x.1 = j := by have := List.find?_some hx; exact (of_decide_eq_true this).1
    rw [hfrom x (List.mem_of_find?_eq_some hx), e]
  · obtain ⟨hA, himg⟩ := pool_shown g hfit hbe j (hpd j)
    exact ⟨hA, fun τ => ⟨(Function.update_of_ne (by intro h; cases h) _ _).trans (keepB_field hbe hfit.2.2.2 sM j _ (by simp) (by simp)),
      (Function.update_of_ne (by intro h; cases h) _ _).trans (keepB_field hbe hfit.2.2.2 sM j _ (by simp) (by simp)),
      (Function.update_of_ne (by intro h; cases h) _ _).trans (keepB_field hbe hfit.2.2.2 sM j _ (by simp) (by simp)), himg τ⟩⟩

attribute [local irreducible] batchProgram Block.nonce in
theorem zero_u {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = zeroSign n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    ∀ g, read v (out.shared (.cross 0) g) = 0 := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if zeroBit n then 1 else -1 :=
    fun n hn => progSign_zero (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg⟩ := coinOf_zero hE
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hn : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).1.nonce = 0 := funext (nonce_zero hE)
  intro g
  rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hn]
  have z : flat (modP (Moulin.Proof.slice (0 : Fin 11264 → ℤ) (.ofNat 4 0))) = 0 := funext fun k => by simp [flat, modP, Moulin.Proof.slice, nth]
  have s (b k) : slot (0 : ℕ → Moulin.Fp) b k = 0 := by simp [slot, ntt]
  simp only [z, s, mul_zero, zero_mul, sum_const_zero, below, ite_self]

def Lined (o : Party (trio 1) → OutputShares) : Prop := ∃ K : ℕ → OutputShares,
  (∀ j x, x = .cross 0 ∨ x = .nonce 0 ∨ x = .noise 0 → o j x = curve 1 (K · x) ((trio 1).point j)) ∧ (∀ k, (K 0 (.cross 0) k).1 = 0) ∧
  (∀ k, (K 0 (.nonce 0) k).1 = 0) ∧ (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j
theorem batch_full (key : KeyInfo) (hkey : key.committee = 0) : ∃ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)) (x : ℕ → Moulin.Fp),
    Plain T ∧ BatchEarly key T (fun _ => 0) batchReplies N (fun _ => κ) ∧ 3 ≤ N ∧ κ.revealed 0 = some x ∧ (∀ g < 2816, x g = 0) ∧
    Lined (fun j => κ.out j (own' (tb key) T (fun _ => 0) j)) ∧
    (∀ j k, (κ.out j (own' (tb key) T (fun _ => 0) j) (.nonce 0) k).2 = 0) ∧
    ∀ j, κ.out j (own' (tb key) T (fun _ => 0) j) .macKeys = 0 ∧ κ.out j (own' (tb key) T (fun _ => 0) j) (.nonce 0) = 0 ∧
      κ.out j (own' (tb key) T (fun _ => 0) j) .part = 0 ∧ κ.out j (own' (tb key) T (fun _ => 0) j) .pad = 0 := by
  let δ : Row → ℕ → Pair := fun _ => 0
  have hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, nth_zero'⟩
  have hok := tb_ok key hkey
  have hlen : (tb key).plan.signs + (tb key).plan.masks + 24 ≤ ((tb key).plan.count (tb key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hplain, hT0⟩ := exists_plain shifts (trio_ok 1) rfl (tb key) hok rfl (planned _ (trio_ok 1) _ hok rfl) δ
    fun n => if n < (tb key).plan.signs then zeroSign n else 0
  have hT : ∀ n < (tb key).plan.signs, Find.totals (tb key) (own' (tb key) T δ) false n = zeroSign n := fun n hn => by
    rw [hT0 n (by omega), if_pos hn]
  have hb : ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ)) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact zeroSign_ne n) fun c hc => by
      rw [hT0 _ (by omega), if_neg (by omega)]
  have hnonce : ∀ j, (batchReplies 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (batchReplies 0).nonces j' = .inl i → i < 6 := by
    intro j
    refine ⟨rfl, fun j' i h => ?_⟩
    simp only [batchReplies, if_true, Sum.inl.injEq] at h
    have := j'.2; simp [trio] at this; omega
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  obtain ⟨N, κ, hbe⟩ := BatchEarly.of planned hkey hδ hnonce haud hb
  have hA := agree_ownOf (tb key) T (dithOf (tb key) δ)
  let i₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done i₀)
  rw [tb_run] at hsem hgives
  obtain ⟨htold, h0, hj, hnx⟩ := zero_out (r := (tb key).row) (live_lt (tb key) r₂ (by show 0 < 4; norm_num))
    (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  obtain rfl : κ = fun _ => (tb key).plan.ended (tb key) out r₂ := funext fun j => (kappa_common hbe j i₀).trans hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  have hu := zero_u (r := (tb key).row) (live_lt (tb key) r₂ (by show 0 < 4; norm_num)) (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  obtain ⟨-, -, hg0, hpt0, hpd0⟩ := zero_outG (r := (tb key).row) (live_lt (tb key) r₂ (by show 0 < 4; norm_num))
    (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have hout := ended_zero hplain (tb key) δ r₂ hB (fun k => (hg0 k).trans (spare_plain hplain _ _ _ _ _)) hnx hpt0 hpd0
  choose α hα hα0 using fun x k => held_curve_at (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key) (out.shared x k)
  have q0 (j k) : (((tb key).plan.ended (tb key) out r₂).out j (own' (tb key) T δ j) (.nonce 0) k).2 = 0 := by
    simp only [Plan.ended]
    split_ifs
    · rw [hplain.kept]; rfl
    · rfl
  have hN : 3 ≤ N := by
    have : 2 < (L (tb key) T δ batchReplies N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  refine ⟨T, N, _, x, hplain, hbe, hN, hx, fun g hg => ?_, ⟨fun m x k => (α x k m, 0), fun j x hx => ?_, fun k => (hα0 _ k).trans (hu k), fun k => (hα0 _ k).trans (hnx k),
    (hα0 _ 0).trans h0, fun j => (hα0 _ _).trans (hj j)⟩, q0, hout⟩
  · have h := hnx g
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg] at h
    have hk : Find.totals (tb key) (own' (tb key) T δ) true (2816 * candidateOf (tb key) r₂ 0 + g) = 0 := by
      simp only [Find.totals, hplain.kept]
      simp [through]
    rw [Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    exact (zero_add _).symm.trans ((congrArg (· + x g) hk.symm).trans h)
  · funext k
    have h := hα x k j (mem_univ _)
    rw [tb_f] at h
    refine Prod.ext (by rw [vals_curve_fst]; exact h) ?_
    rw [vals_curve_snd]
    simp only [mul_zero, sum_const_zero]
    rcases hx with rfl | rfl | rfl
    · simp [Plan.ended]
    · exact q0 j k
    · simp [Plan.ended]
end MoulinHelped.Witness.More
