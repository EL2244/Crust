import MoulinHelped.Threshold.Proof.Unnamed.Ready
import MoulinHelped.Threshold.Signs
import MoulinHelped.Witness.NonzeroKey.All
/-! # A run to a valid signature under a key other than 0, whose replies name no message -/
open Common Common.Hop Shared.Gauss MoulinMajority MoulinHelped.Correct MoulinMajority.Check Moulin.Proof.OneKey MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.Witness.More.Bare
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Threshold (Plays Unnamed)

theorem key_made : ∀ (g : Oracles) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ T δ, ∃ r : ℕ → Broadcast (trio 1), ∃ N κ wd key, (∀ n, (r n).request.1 = []) ∧ KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd 9 key ∧ Common.image (g (Box.Ora.a key.rho)) s = key.t ∧
    ∃ c : ℕ → Vals, cut (2944, 1280) (c 0) = keyAndGram Class.c32.row s ∧ TrueTags (c 0) ∧ ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd)
      (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j) = curve 1 c ((trio 1).point j) := by
  intro g s hs hb
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts (Keyed.sgKey s) Keyed.sgKey_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    Keyed.program_sure_key t 0 htm _ hT
  have hold : mk0.parties = univ := trio_on_zero
  have hz : Keyed.KeyKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) s := Keyed.key_out (i := ⟨0, by decide⟩) (trio_ok 1) rfl mk0_ok
    (agree_ownOf mk0 T (dithOf mk0 δ)) (replies_true mk0 (own' mk0 T δ) keyR fun _ => ⟨rfl, empty_subset _⟩) (he.done _) hs hb hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j
  have ne : (univ : Finset (Party (trio 1))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := Keyed.key_stored g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ne hs hz
  obtain ⟨c, hc0, tags, hc⟩ := Keyed.key_shared g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl hs hz
  exact ⟨T, δ, keyR, N, _, _, key, (fun n => by unfold keyR; split_ifs <;> rfl), he, key_late_of' (fun _ => wide_zero _) hnf (fun j => ⟨8, by omega, hst j⟩)
    (fun j => ⟨9, le_rfl, hrep j⟩) hhome, hT0, c, hc0, tags, fun j => hc j (by rw [hold]; exact mem_univ _)⟩
theorem ready_keyed {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ')
    (plain : ∀ n, (r n).request.1 = []) :
    ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
      (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ Plays g (z.1, z.2.1) ∧
      (D (tb key) T' δ' batchReplies N').past <:+ D₀.past ∧ (∀ j, runAt (tb key) T' δ' batchReplies N' j ∈ z.1.runs) ∧
      z.1.tables.lookup (rid₀ (tb key) T' δ' batchReplies) = some T' ∧
      (∃ no, (∀ j, (own j).1 = no) ∧ (z.1.committed.map (·.1))[no]? = some (rid₀ (tb key) T' δ' batchReplies)) ∧
      (∀ A : ℕ → Vals, (∀ j, (own j).2 .key - (own j).2 .keyMask = curve 1 A ((trio 1).point j)) →
        ∀ j, (p j).maskedKey = fun k => (cut (2816, 0) (A 0) k).1) ∧
      (∀ j, let y := shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j)
        (own j).2 .key = cut (2944, 1280) y ∧ (j, key, y) ∈ z.2.1.stored) ∧ ∀ j, (p j).A = g (Ora.a key.rho) ∧
      (∀ x, x ≠ .key → x ≠ .pad → x ≠ .part → (own j).2 x = (κ' j).out j (own' (tb key) T' δ' j) x) ∧
      (p j).image = fun τ => ((κ' j).revealed τ).map fun x (k : Fin (6 * 256)) =>
        (((D (tb key) T' δ' batchReplies N').reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded (tb key) x 0) k := by
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, hrep, hfit, hfrom⟩ := key_fits_from he hl plain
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
  obtain ⟨ys, w₂, hp₂, hw₂, hlen₂, hpass⟩ := early_pathN g (tb key) T' δ' batchReplies (fun n => by unfold batchReplies; split_ifs <;> rfl) pins hbe.dith (by rfl) hok hbe.long hbe.calm κ'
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
  obtain ⟨zs, sF, hp₃, hsF⟩ := late_roundsN g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
    (fun j => (entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).runNo) (D (tb key) T' δ' batchReplies N')
    (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) (by rfl)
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
    hall.2.2 .init, Dl_suffix g _ _ _ _ _ 2, fun j => ?_,
    hw₂.table (.inl (by have := hbe.long; omega)), ⟨_, fun _ => rfl, by
      rw [hpass]
      refine List.getElem?_idxOf ?_
      unfold passedAfter; split_ifs with h
      exacts [lookup_isSome_iff.1 h, by simp]⟩,
    fun A hA j => Keyed.load_d g key _ _ _ (fun i => by
      simpa only [update_of_ne (show Output.key ≠ .part from nofun), update_of_ne (show Output.keyMask ≠ .part from nofun)] using hA i) j (hpd j),
    fun j => ?_, fun j => ?_⟩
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
    have e₀ : keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM j .key = cut (2944, 1280) y := by
      rw [keepB, update_self, hy', Option.getD_some]
    dsimp only
    rw [update_of_ne (show Output.key ≠ .part from nofun), e₀]
    simp only [State.share, Task.parties, mem_univ, if_true, Option.map_eq_some_iff] at hy'
    obtain ⟨⟨i, key', y'⟩, hx, rfl⟩ := hy'
    obtain ⟨rfl, rfl⟩ : i = j ∧ key' = key := by have := List.find?_some hx; exact of_decide_eq_true this
    have e₁ := hfrom _ (List.mem_of_find?_eq_some hx)
    dsimp only at e₁ ⊢
    exact ⟨congrArg _ e₁, e₁ ▸ recs_path g hpath.1 _ (List.mem_of_find?_eq_some hx)⟩
  · exact ⟨(pool_shown g hfit hbe j (hpd j)).1, fun x h1 h2 h3 => (update_of_ne h3 _ _).trans (keepB_field hbe hfit.2.2.2 sM j x h1 h2),
      pool_image g hfit hbe j (hpd j)⟩
variable (g : Oracles) in
theorem wave_sent_at (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) {P : Pick} (hgo : ∀ j, Keyed.GoesAt g own p D₀ m P j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧
      ∃ lb cb, fit (trio 1).point D₀.task.parties D₀.task.f lb = some cb ∧ (cb 0 0).1 = 1 ∧ ∀ j, ∃ a ∈ s'.runs, a.party = j ∧ a.own = own j ∧
        a.wait.isSome ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] m).past ∧ ∃ b₁ b₂ b₃ b₄ b₅ b₆,
          a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = cut (0, 1536 * 1) (signW (p j).A [0] (own j).2) ∧
          b₅.entry j = lb j ∧ b₆.toCoordinator = Keyed.zAt P.c (own j).2 := by
  have hnf := wave_nofail_of g own p D₀ [0] m fun j => (hgo j).go
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (by rw [hlen]; omega) j (hnf n hn j)
  have hcalm := lcalm_ofW D₀.task g (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 hq
    (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at hcalm
  have hlq0 : ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j = waveQ₀ g p D₀ [0] m j ∧
      (lateAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQ₀_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : LHalfW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m)
      (fun j => base + j.val) 0 ∅ s := by
    refine ⟨fun j _ => ?_, fun i _ m' hm f k hf hie => ?_, fun i _ m' hm key sh h => ?_, fun i _ m' hm key h => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQ₀, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQ₀_fly g p D₀ [0] m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i).2).entry = 0 := hen _
      rw [this]; exact htags i
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
  obtain ⟨xs, s', hp, hs', hkeep⟩ := late_roundsN' g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 5 0 s le_rfl h0
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨-, -, -, d4, -, -, -, -, e4, acc⟩ := hgo j₀
  refine ⟨xs, s', hp, hkeep, _, d4, e4, acc, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a4⟩ := hgo j
  have hl : liveW g D₀.task (p j) [0] (muAt g (p j) m) c2 ≠ [] := by rw [Keyed.liveW_of _ pk]; simp
  have tk := Keyed.takenW_of _ pk a4
  have ht : takenW g D₀.task (p j) [0] (muAt g (p j) m) c2 c4 ≠ [] := by rw [tk]; simp
  obtain ⟨f₁, k₁, e₁, hstep, hb₁⟩ := wave_two_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j)
  obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
  have q₁ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).trans e₁
  have q₅ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 j).trans e₅
  choose f k hf using fun n (hn : n ≤ 5) => hfly n hn j
  have five (i) : ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i = .send f k ∧ f.spread = false := by
    obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, -⟩ := (hgo i).go
    obtain ⟨f, k, e, s⟩ := wave_five_step g D₀.task i (p i) [0] m (muAt g (p i) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 i) _ _ _ h1 h2 hl h3
    exact ⟨f, k, (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i).trans e, s⟩
  refine ⟨_, List.mem_of_getElem? hr, hseat, by simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun],
    by rw [(lrunW_fly g D₀.task univ _ _ _ _ q₅).1]; rfl, by rw [hdg, DlW_t]; rfl,
    by rw [hdg]; rfl, (f 0 (by omega)).body (own j).2, f₁.body (own j).2, (f 2 (by omega)).body (own j).2, (f 3 (by omega)).body (own j).2,
    (f 4 (by omega)).body (own j).2, f₅.body (own j).2, ?_, ?_, ?_, ?_⟩
  · simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun, List.map_cons, List.map_nil]
  · exact hb₁ _
  · have ns : ¬ lateSpread univ (lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4) := by
      rintro ⟨i, -, f, k, e, s⟩
      obtain ⟨f', k', e', s'⟩ := five i
      cases e.symm.trans e'; rw [s'] at s; cases s
    simp only [heardAtW, lateGot, if_neg ns, lateView, decide_eq_false ns, honest, formReply, hf 4 (by omega), hold]
    simp
  · rw [hb₅, tk, Keyed.zAt]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [Keyed.chalW_of _ pk]
attribute [local irreducible] pickOffset least Up.Table.pick in
theorem _root_.MoulinHelped.Threshold.signing_run : ∃ (G : Setup) (o : Oracles) (z : GameState G) (v : Correct.Phase G) (S K ts m past sid : _),
    G.Ok ∧ G.corrupt = ∅ ∧ Plays o z ∧ v.d = ⟨.batch S v.key K, { request := (ts, m) } :: past⟩ ∧ ts ≠ [] ∧ v.d.task.Ok ∧ v.d.sid = some sid ∧ z.2.Signed v.d ∧
    fixed o (Threshold.gives v v.Completed (fun z A a s q σ => Threshold.TruePart v z a ∧ v.Tested o z A a s q σ True) z) = .pure true := by
  have batch := Keyed.batch_made; have facts := Keyed.key_facts; have ver := Keyed.verifies
  obtain ⟨rng, pass, hbits, s2, gate⟩ := facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, t1, hver⟩ := ver
  obtain ⟨T, δ, r, N, κ, wd, key, plain, he, hl, hT, Kr, hK0, tags, hKy⟩ := key_made g s₁ rng hbits
  let Ky (m : ℕ) : Vals := cut (2944, 1280) (Kr m)
  change Ky 0 = _ at hK0
  obtain ⟨T', δ', N', κ', hbe, hN', ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, hfields, hshare⟩ := batch.1 key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, play, hsuf, hruns₀, htab, ⟨no, hno, hpass⟩, hd, hkey, hown⟩ := ready_keyed he hl hbe plain
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := batch.2 key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => (hown j).1.trans (hA₁ _)
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₁)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have ht : D₀.task = tb key := hat.task
  have hold : D₀.task.parties = univ := by rw [ht]; rfl
  have hf : D₀.task.f = 1 := by rw [ht]; exact tb_f key
  have inj : Set.InjOn (trio 1).point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [ht]; exact Keyed.trio_many key
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j).2 x = curve 1 (K · x) ((trio 1).point j) :=
    ((hown j).2.1 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x hx)
  have onY (j) : (own j).2 .key = curve 1 Ky ((trio 1).point j) := (hkey j).1.trans ((congrArg _ (hKy j)).trans (cut_line ..))
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) ((trio 1).point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), onY j]
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  have hsane : w.Sane Task.plan := sane_reached (trio_ok 1) hat.reached
  let a := runAt (tb key) T' δ' batchReplies N' j₀
  have adg : a.transcript = D (tb key) T' δ' batchReplies N' := runAt_dg ..
  have akept : a.result = some κ' := by
    obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    simp only [a, runAt, hbe.done j₀]
  obtain ⟨n, hn⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ (tb key) T' δ' batchReplies) := by rw [adg, hn]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns₀ j₀)
  have four : 4 ≤ N' := by
    have := (Later.kept_long (trio_ok 1) (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript (trio 1)) (h : (D (tb key) T' δ' batchReplies N').past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L (tb key) T' δ' batchReplies N').reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_zero _ _ _ _ (List.getElem_mem _)
  have rho : Common.image A₁ (rounded (tb key) u 0) = Common.image A₁ ρ₁ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₁) := by
    rw [(hown j).2.2]
    simp only [hu, word _ (List.suffix_refl _), hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    Keyed.signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hdv := hd (fun m => Ky m - K m .keyMask) fun j => by rw [onY, onK j .keyMask (by simp), Keyed.curve_less]
  have hgo : ∀ j, Keyed.GoesAt g own p D₀ msg₁ P j := fun j => by
    refine Keyed.wave_fits_at D₀.task univ (fun j => (own j).2) p (fun j => muAt g (p j) msg₁) msg₁ (subset_univ _) inj (fun a _ => trio_point_le a)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) hdv (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ g p D₀ [0] msg₁) (fun _ => rfl) j
    · rw [Keyed.pickW_eq, hc, img, hA, ht, ← pick, ← hwt, Keyed.image_sum]
      refine congrArg₂ (Up.Table.pick g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, hat.pool j, hA]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, ht]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  obtain ⟨xs, s₁', ⟨hp₁, on₁⟩, -, -, hrec, htag, -, -, hruns⟩ := waves_only g D₀ d hat.inj own p [0] msg₁ (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; rw [img]; nofun) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j)
    (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  have hreach : Reached g (w, (s₁', b)) := ⟨_, Path.append _ hp₀ hp₁⟩
  obtain ⟨ys, s₂, hp₂, hkeep, lb, cb, hlb, hcb, hsent⟩ := wave_sent_at g own p D₀ msg₁ hold hgo w s₁' b
    s.runs.length (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have hend : Reached g (w, (s₂, b)) := hreach.elim fun _ h => ⟨_, Path.append _ h hp₂.1⟩
  have wl (j) (_ : j ∈ D₀.task.parties) : cut (0, 1536 * 1) (signW (p j).A [0] (own j).2) =
      curve D₀.task.f (fun m => cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' m (.nonce 0))))) ((trio 1).point j) := by
    rw [hA, hf, lin_on_curve (lin_signW A₁ [0]) (.nonce 0) (signW_reads A₁) (onc j _ (by simp [read4]))]
    exact map_curve (cutL _) ..
  obtain ⟨cw, hcw⟩ := fit_of_curve wl
  have cw0 := fit_unique inj (fun a _ => trio_point_le a) many hcw wl 0 (Nat.zero_le _)
  have zl (j) (_ : j ∈ D₀.task.parties) : Keyed.zAt P.c (own j).2 = curve D₀.task.f (fun m => Keyed.zAt P.c (K' m)) ((trio 1).point j) := by
    rw [hf]; exact lin_keep (lin_signZs _ _) (Keyed.zAt_reads _) (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = Keyed.zAt P.c (K' 0) := fit_unique inj (fun a _ => trio_point_le a) many hcz zl 0 (Nat.zero_le _)
  let v : Phase (trio 1) := ⟨no, key, waveDg D₀ [0] msg₁, 0, κ'.revealed, fun j => cut (0, 1536 * 1) (signW (p j).A [0] (own j).2), lb,
    fun j => Keyed.zAt P.c (own j).2, cw, cb, cz, (modq ρ₁.1, modq ρ₁.2)⟩
  have hdt : v.d.task = tb key := ht
  have vimg : v.image A₁ 0 = Common.image A₁ ρ₁ := funext fun k => by
    simp only [Phase.image, word v.d (hsuf.trans (List.suffix_cons _ _)), show v.told 0 = some u from hu, Option.getD_some, hdt, rho]
    exact zero_add _
  have H (pick) : v.Completed (w, s₂) A₁ pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩,
    hat.report.imp fun j h => hkeep.2.2.2 _ (reports_path hp₁ _ h), ⟨hruns₀ j₀, by rw [arid]; rfl, by rw [arid]; exact hpass, κ', akept, rfl⟩,
    vimg⟩,
    fun j _ => by
      obtain ⟨b, h1, h2, h3, h4⟩ := hsent j
      exact ⟨b, h1, h2, h3.trans (Prod.ext (hno j) rfl), h4⟩,
    ⟨hcw, hlb, hcz⟩⟩
  have dig : v.digits A₁ 0 = some wt := by
    show some (enc' 14 fun k => (cw 0 (1536 * 0 + k)).2 + v.image A₁ 0 k) = _
    rw [vimg, cw0, ← hwt, Keyed.image_sum]
    exact congrArg (some ∘ enc' 14) (funext fun k => congrArg (· + _) (by rw [mul_zero, zero_add]; exact W0 k))
  have gA : g (Box.Ora.a v.key.rho) = A₁ := hA₁ _
  have pk : Correct.picksAt g v 0 = some P := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), gA, dig, Option.bind_some, hdt]
    exact pick
  have tk : v.taken (Correct.picksAt g v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt g v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using hcb)
  have tot : secretOf v.d.task.parties v.d.task.f (fun j => (own j).2) (.nonce 0) = K 0 (.nonce 0) :=
    (curve_total (trio_ok 1) (hdt ▸ tb_ok key hl.home) (by rw [hdt]; rfl) (Lin.name (.nonce 0)) (c := (K · (.nonce 0)))
      fun j _ => by rw [show v.d.task.f = 1 from hf]; exact onK j _ (by simp)).symm
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have y1 : (v.y fun j => (own j).2).1 = modq μ₁.1 + modq ρ₁.1 := funext fun k => by
    show (secretOf v.d.task.parties v.d.task.f (fun j => (own j).2) (.nonce 0) k).2 + _ = _
    rw [tot, low]; rfl
  have sum1 : modq (μ₁ + ρ₁).1 = modq μ₁.1 + modq ρ₁.1 := funext fun _ => Int.cast_add _ _
  have vz : v.z (Correct.picksAt g v) P = modq (μ₁ + ρ₁).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [Phase.z, tk, sum1]
    funext k
    show (cz 0 (1280 * 0 + k)).2 + Correct.offset P.k k + modq ρ₁.1 k = _
    rw [mul_zero, zero_add, cz0, Keyed.zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]
    simp only [Pi.add_apply]; ring
  have at' : a.transcript.task = tb key := by rw [adg]; rfl
  have mate (i) := mate_runAt hsane hN' (hruns₀ i) at' (by rw [adg])
  have f0 : roundedSum w a.transcript 0 = 0 := funext fun k => by
    refine Eq.trans (sum_congr (by rw [at']) fun i _ => ?_) (hfields (2816 * roundingPair a.transcript 0 + k))
    have long := log_long hsane hN' (hruns₀ i)
    rw [mate, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
      told_runAt rfl rfl hsane hN' (hruns₀ i) htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))]
  have part : Threshold.TruePart v (w, s₂) a := ⟨by rw [at']; rfl, by
    show _ = both (roundedSum w a.transcript 0) + (modq (rounded v.d.task ((v.told 0).getD 0) 0).1, modq (rounded v.d.task ((v.told 0).getD 0) 0).2)
    rw [f0, show v.told 0 = some u from hu, Option.getD_some, hdt, r1, r2]
    exact (zero_add _).symm⟩
  obtain ⟨sid, hs⟩ : ∃ sid, v.d.sid = some sid := by
    unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (show v.d.past ≠ [] from List.cons_ne_nil _ _)]; exact ⟨_, rfl⟩
  refine ⟨trio 1, g, (w, s₂), v, univ, 4, [0], msg₁, D₀.past, sid, trio_ok 1, rfl, hp₂.2.2 (on₁ play), congrArg (Transcript.mk · _) hat.task,
    nofun, hdt ▸ tb_ok key hl.home, hs, fun j _ => .inl ⟨_, hkeep.1 _ (htag j (hmem j) (by rw [hold]; exact mem_univ _)), rfl, rfl⟩, fails_of (a := a) (o := fun j => (own j).2) pk (gA ▸ dig) (by rw [tk]; simp [v])
    (gA ▸ H _) (by rw [gA, vz]; exact acc) ?_⟩
  rw [gA, vz]
  refine not_not.2 ⟨trivial, part, trivial, by rw [show v.key = key from rfl, hpk, ← Pc]; exact t1, Pc ▸ Live.fine_weight, disjoint_empty_right _, ?_, others, s₁, ⟨rng, pass, hT, Kr, hK0, tags, fun j _ => ?_⟩, s2,
    by rw [y1, ← sum1]; rfl, fun l ne hl => less l ne ?_⟩
  · have m0 (k) : Correct.mask w a.transcript 0 k = 0 := sum_eq_zero fun i _ => by
      have ho : w.own (runAt (tb key) T' δ' batchReplies N' i) = own' (tb key) T' δ' i := by
        rw [← own_ge_two (tb key) T' δ' batchReplies rfl (n := N') (by omega) i, hn]
        simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
      rw [mate, Option.elim_some, ho, at', hshare]
    obtain ⟨e1, e2⟩ := batch.2 key (fun k => v.x (fun j => (own j).2) k - Correct.mask w a.transcript 0 k) fun k hk => by
      rw [m0, sub_zero, Phase.x, show v.τ = 0 from rfl, tot, hn0 k hk]
    show _ = both (roundedSum w a.transcript 0) + _
    rw [f0, at', show v.τ = 0 from rfl, e1, e2]
    exact (zero_add _).symm
  · have := hkeep.2.2.1 _ (hrec ▸ (hkey j).2)
    rw [hKy] at this
    rw [show (trio 1).f v.key.committee = 1 from tb_f key]
    exact this
  · rwa [y1, show v.pub.1 = modq ρ₁.1 from rfl, add_sub_cancel_right] at hl
end MoulinHelped.Witness.More.Bare
