import MoulinHelped.Proof.Correct.Nonce
import MoulinHelped.Proof.Correct.Phase
import MoulinHelped.Proof.Redraw.AfterRid
import MoulinHelped.Witness.Correct.Met
import MoulinHelped.Witness.Runs.MoreSigAll
open Common Moulin.Proof MoulinMajority MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval)
variable {G : Setup}

theorem ready_tied {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') :
    ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
      (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ z.2.1.sessions = [] ∧
      (D (tb key) T' δ' batchReplies N').past <:+ D₀.past ∧ (∀ j, runAt (tb key) T' δ' batchReplies N' j ∈ z.1.runs) ∧
      z.1.tables.lookup (rid₀ (tb key) T' δ' batchReplies) = some T' ∧
      (∃ no, (∀ j, (own j).1 = no) ∧ (z.1.committed.map (·.1))[no]? = some (rid₀ (tb key) T' δ' batchReplies)) ∧
      (∀ i j, (κ' i).revealed = (κ' j).revealed → (p i).image = (p j).image) ∧ ∀ j, (p j).A = g (Ora.a key.rho) ∧ ∀ τ,
      (own j).2 (.nonce τ) = (κ' j).out j (own' (tb key) T' δ' j) (.nonce τ) ∧
      (own j).2 (.noise τ) = (κ' j).out j (own' (tb key) T' δ' j) (.noise τ) ∧
      (((κ' j).revealed τ).isSome → (p j).image τ ≠ none) := by
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, hrep, hfit⟩ := key_fits' he hl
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
    fun i j h => by rw [pool_image g hfit hbe i (hpd i), pool_image g hfit hbe j (hpd j), h], fun j => ?_⟩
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
  · obtain ⟨hA, himg⟩ := pool_shown g hfit hbe j (hpd j)
    exact ⟨hA, fun τ => ⟨(Function.update_of_ne (by intro h; cases h) _ _).trans (keepB_field hbe hfit.2.2.2 sM j _ (by simp) (by simp)),
      (Function.update_of_ne (by intro h; cases h) _ _).trans (keepB_field hbe hfit.2.2.2 sM j _ (by simp) (by simp)), himg τ⟩⟩

variable (g : Oracles) (t : Task G) in
theorem wave_five_step (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals)) {c1 c2 c3 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) (h3 : fit G.point t.parties t.f γ3.2 = some c3) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3]).2 = .send f k ∧ f.spread = false := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨_, _, rfl, rfl⟩
variable (g : Oracles) in
theorem wave_sent (hH : ∀ y, g (Ora.h y) = Chain.full) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) (hA : ∀ j, (p j).A = 0)
    (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo g own p D₀ [0] m j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧
      ∃ lb cb, fit (trio 1).point D₀.task.parties D₀.task.f lb = some cb ∧ (cb 0 0).1 = 1 ∧ ∀ j, ∃ a ∈ s'.runs, a.party = j ∧ a.own = own j ∧
        a.wait.isSome ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] m).past ∧ ∃ b₁ b₂ b₃ b₄ b₅ b₆,
          a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = 0 ∧ b₅.entry j = lb j ∧ b₆.toCoordinator = 0 := by
  have hnf := wave_nofail_of g own p D₀ [0] m hgo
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
  obtain ⟨-, d2, -, d4, -, -, -, -, e4, et⟩ := hgo j₀
  have acc : (d4 0 0).1 = 1 := by
    unfold takenW at et
    rw [liveW_zero D₀.task hH] at et
    by_contra n
    exact et (List.filter_cons_of_neg (by simpa using n))
  refine ⟨xs, s', hp, hkeep, _, d4, e4, acc, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo j
  obtain ⟨f₁, k₁, e₁, hstep, hb₁⟩ := wave_two_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j)
  obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
  have q₁ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).trans e₁
  have q₅ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 j).trans e₅
  choose f k hf using fun n (hn : n ≤ 5) => hfly n hn j
  have five (i) : ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i = .send f k ∧ f.spread = false := by
    obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, -⟩ := hgo i
    obtain ⟨f, k, e, s⟩ := wave_five_step g D₀.task i (p i) [0] m (muAt g (p i) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 i) _ _ _ h1 h2 hl h3
    exact ⟨f, k, (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i).trans e, s⟩
  refine ⟨_, List.mem_of_getElem? hr, hseat, by simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun],
    by rw [(lrunW_fly g D₀.task univ _ _ _ _ q₅).1]; rfl, by rw [hdg, DlW_t]; rfl,
    by rw [hdg]; rfl, (f 0 (by omega)).body (own j).2, f₁.body (own j).2, (f 2 (by omega)).body (own j).2, (f 3 (by omega)).body (own j).2,
    (f 4 (by omega)).body (own j).2, f₅.body (own j).2, ?_, ?_, ?_, ?_⟩
  · simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun, List.map_cons, List.map_nil]
  · rw [hb₁, hA, signW_zero (hnx j)]
    funext k; simp [cut]
  · have ns : ¬ lateSpread univ (lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4) := by
      rintro ⟨i, -, f, k, e, s⟩
      obtain ⟨f', k', e', s'⟩ := five i
      cases e.symm.trans e'; rw [s'] at s; cases s
    simp only [heardAtW, lateGot, if_neg ns, lateView, decide_eq_false ns, honest, formReply, hf 4 (by omega), hold]
    simp
  · rw [hb₅]
    refine ofQ_byTry_zero fun τ hτ => ?_
    unfold takenW at hτ
    rw [liveW_zero D₀.task hH] at hτ
    obtain rfl := List.mem_singleton.1 (List.mem_of_mem_filter hτ)
    rw [signZ_zero (chalW_zero D₀.task hH _ _ _) (hnx j), nth_zero']

theorem words_zero (t : Task (trio 1)) (o) : ∀ n, ∀ r ∈ replies t o batchReplies n, r.word = 0
  | 0, _, h => nomatch h
  | n + 1, r, h => by
    rcases List.mem_append.1 h with h | h
    · exact words_zero t o n r h
    · rw [List.mem_singleton.1 h]
      show (batchReplies n).word = 0
      unfold batchReplies; split_ifs <;> rfl
open MoulinHelped.Correct in
theorem fails_of {v : Phase G} {good} {g : Oracles} {z : GameState G} {p wt} (hp : picksAt g v v.τ = some p)
    (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (tk : v.τ ∈ v.taken (picksAt g v)) {a o} (H : v.Completed z (g (.a v.key.rho)) (picksAt g v) a o)
    (acc : Accepted g (v.key.pk (g (.a v.key.rho))) v.msg (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)))
    (bad : ¬ good z (g (.a v.key.rho)) a o p (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) True) :
    fixed g (fails v v.Completed good z) = .pure true := by
  rw [fails_eq, hp, hw]
  dsimp only
  rw [Up.fixed_bind, acc, PMF.pure_bind, Up.fixed_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨tk, a, o, H, bad⟩)
attribute [local irreducible] pickOffset least
theorem accepted_zero (key : KeyInfo) (r : Row) (m : Bytes) (z : Vec 5 Fq) (hz : ∀ k, z k = Correct.offset (least r 0 (enc' 14 0) 0) k) :
    Correct.Accepted Chain.table (key.pk 0) m (Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ z) := by
  have bk : bucket (Moulin.Proof.moved 0 (enc' 14 0) (least r 0 (enc' 14 0) 0)) = 0 := by
    have z : enc' 14 (0 : Vec 6 Fq) = 0 := funext fun i => by simp [enc', q]
    have c (j) : column 0 j = 0 := rfl
    rw [Moulin.Proof.moved, c, c, Correct.rot_zero, Correct.rot_zero, z]
    funext i; simp only [bucket, Pi.add_apply, Pi.zero_apply, add_zero, zero_add]; rfl
  have rc (z) : Correct.recomputed (key.pk 0) 0 z = 0 := funext fun i => by
    simp [Correct.recomputed, KeyInfo.pk, Chain.app_zero, Chain.scale_left]
  refine Correct.assembles' (r := r) (Correct.picked_iff.2 ?_) ?_ (fun k => ⟨0, by norm_num, ?_⟩) ?_
  · rw [Up.Table.pick]
    simp only [Chain.table_h, Chain.ball_full, Chain.first_zero, Option.map_some]; rfl
  · rw [show z = 0 + Chain.shiftOf (least r 0 (enc' 14 0) 0) from funext fun k => (hz k).trans (zero_add _).symm]
    exact (Chain.small_shift _).trans_lt (by norm_num)
  · exact (congrFun (rc _) k).trans (Eq.trans (by simp) (congrArg (fun w : Vec 6 (ZMod 16) => (523776 * (w k).val + ((0 : ℤ) : Fq) : Fq)) bk).symm)
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_))) (Nat.zero_le _)
    simp only [Correct.assemble, decide_eq_true_eq, not_not]
    exact (congrArg (useHint false) (congrFun (rc _) i)).trans ((Correct.high_small (x := 0) (by norm_num)).trans (congrFun bk i).symm)
theorem completes : Correct.Completes := by
  obtain ⟨T, δ, r, N, κ, wd, M, key, he, hl⟩ := key_at_table
  obtain ⟨T', N', κ', x, hplain, hbe, hN', hx, hx0, ⟨X, C, hX, hC, h0, hj⟩, hq0⟩ := batch_zero key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hwv, hsuf, hruns₀, htab, ⟨no, hno, hpass⟩, himg, hown⟩ := ready_tied he hl hbe
  have hA : ∀ j, (p j).A = 0 := fun j => (hown j).1
  have hgo := wave_goes Chain.table key own p D₀ 0 [] (fun _ => rfl) hat.task hA
    ⟨X, C, fun j => ((hown j).2 0).1.trans (hX j), fun j => ((hown j).2 0).2.1.trans (hC j), h0, hj⟩
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  have hold : D₀.task.parties = univ := by rw [hat.task]; rfl
  obtain ⟨xs, s₁, hp₁, -, -, hrec, htag, -, -, hruns⟩ := waves_only Chain.table D₀ d hat.inj own p [0] [] (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact ((hown j).2 0).2.2 (by rw [hx]; rfl)) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j)
    (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  have hreach : Reached Chain.table (w, (s₁, b)) := ⟨_, Path.append _ hp₀ hp₁⟩
  obtain ⟨ys, s₂, hp₂, hkeep, lb, cb, hlb, hcb, hsent⟩ := wave_sent Chain.table (fun _ => rfl) own p D₀ [] hold hA
    (fun j k => by rw [((hown j).2 0).1]; exact hq0 j k) hgo w s₁ b
    s.runs.length (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have hend : Reached Chain.table (w, (s₂, b)) := hreach.elim fun _ h => ⟨_, Path.append _ h hp₂.1⟩
  have hsane : w.Sane Task.plan := sane_reached (trio_ok 1) hend
  have hdt : (waveDg D₀ [0] []).task = tb key := hat.task
  obtain ⟨c0, hc0⟩ := fit_zero_some (trio 1).point D₀.task.parties D₀.task.f
  have z0 : c0 0 = 0 := fit_zero_at _ _ (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a) _
    (by rw [hold, show D₀.task = tb key from hat.task, tb_f, Finset.card_fin]; simp [trio]) (fun _ _ => rfl) hc0
  let a := runAt (tb key) T' (fun _ => 0) batchReplies N' j₀
  have adg : a.transcript = D (tb key) T' (fun _ => 0) batchReplies N' := runAt_dg ..
  have akept : a.result = some κ' := by
    obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    simp only [a, runAt, hbe.done j₀]
  obtain ⟨n, hn⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ (tb key) T' (fun _ => 0) batchReplies) := by rw [adg, hn]; exact D_rid ..
  let v : Phase (trio 1) := ⟨no, key, waveDg D₀ [0] [], 0, κ'.revealed, fun _ => 0, lb, fun _ => 0, c0, cb, c0, 0⟩
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns₀ j₀)
  have four : 4 ≤ N' := by
    have := (Later.kept_long (trio_ok 1) (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word : (v.d.reply 4).word = 0 := by
    obtain ⟨l, e⟩ := hsuf.trans (List.suffix_cons ({ request := ([0], []) } : Broadcast (trio 1)) _)
    have e' : v.d.past = l ++ (L (tb key) T' (fun _ => 0) batchReplies N').reverse := e.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_zero _ _ _ _ (List.getElem_mem _)
  have img : v.image 0 0 = 0 := funext fun k => by
    simp only [Phase.image, word, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have H (pick) : v.Completed (w, s₂) 0 pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩,
    hat.report.imp fun j h => hkeep.2.2.2 _ (reports_path hp₁ _ h), ⟨hruns₀ j₀, by rw [arid]; rfl, by rw [arid]; exact hpass, κ', akept, rfl⟩,
    by rw [show v.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩,
    fun j _ => by
      obtain ⟨b, h1, h2, h3, h4⟩ := hsent j
      exact ⟨b, h1, h2, h3.trans (Prod.ext (hno j) rfl), h4⟩,
    ⟨hc0, hlb, hc0⟩⟩
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (c0 0 (1536 * 0 + k)).2 + v.image 0 0 k) = _
    rw [img, z0]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : Correct.picksAt Chain.table v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show Chain.table (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [Chain.table_h, Chain.ball_full, Chain.first_zero, Option.map_some]
  have tk : v.taken (Correct.picksAt Chain.table v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt Chain.table v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using hcb)
  refine ⟨trio 1, Chain.table, (w, (s₂, b)), v, trio_ok 1, hend, fails_of pk dig (by rw [tk]; simp [v]) (H _) ?_ (not_not.2 ⟨trivial, ?_, ?_⟩)⟩
  · exact accepted_zero _ _ _ _ fun k => by
      show (c0 0 _).2 + Correct.offset _ k + 0 = _
      rw [z0, add_zero]; exact zero_add _
  · exact disjoint_empty_right _
  · have at' : a.transcript.task = tb key := by rw [adg]; rfl
    have f0 : roundedSum w a.transcript 0 = 0 := funext fun k =>
      dy_zero rfl rfl hplain hsane hN' hruns₀ htab at' (by rw [adg]) _
    have m0 (k) : Correct.mask w a.transcript 0 k = 0 := sum_eq_zero fun i _ => by
      have ho : w.own (runAt (tb key) T' (fun _ => 0) batchReplies N' i) = own' (tb key) T' (fun _ => 0) i := by
        rw [← own_ge_two (tb key) T' (fun _ => 0) batchReplies rfl (n := N') (by omega) i, hn]
        simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
      rw [mate_runAt hsane hN' (hruns₀ i) at' (by rw [adg]), Option.elim_some, ho, at', Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl,
        hplain.kept, smul_zero, hplain.pad]
      simp
    have x0 (k) (hk : k < 2816) : v.x (fun j => (own j).2) k = 0 := by
      obtain ⟨δ, h1, h2, -⟩ := Correct.nx_form (trio_ok 1) hsane hca akept at' hx hk
      rw [Phase.x, (Correct.total_fst (trio_ok 1) (t := v.d.task) (hdt ▸ tb_ok key hl.home) (by rw [show v.d.task = tb key from hdt]; rfl) _ _ _).1]
      refine sum_eq_zero fun j _ => ?_
      rw [show v.τ = 0 from rfl, ((hown j).2 0).1, h1, h2 (by rw [at']; rfl), hx0 k hk, at', Plan.cx_plain rfl, hplain.kept]
      simp
    rw [show v.τ = 0 from rfl, f0, rounded_zero _ fun k hk => by rw [x0 k hk, m0, sub_zero]]
    exact Prod.ext (funext fun _ => by simp [both, modq, v]) (funext fun _ => by simp [both, modq, v])
theorem _root_.MoulinHelped.Correct.witnesses : Correct.Witnesses := ⟨Correct.met, completes⟩
end MoulinHelped.Witness.More
