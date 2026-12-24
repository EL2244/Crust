import MoulinHelped.Witness.Runs.MoreSigWaves
import MoulinHelped.Witness.Runs.RestReady
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem Dl_suffix {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) : ∀ n, D₀.past <:+ (Dl g t S own D₀ q₀ n).past
  | 0 => List.suffix_refl _
  | n + 1 => (Dl_suffix g t S own D₀ q₀ n).trans (List.suffix_cons _ _)

theorem tail_image {G : Setup} (g : Oracles) (t : Task G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp))
    (l : Party G → Vals) (F : (ℕ → Vals) → Vals × Vals) {p : ReadyBatch}
    (h : (servedLog g (some <$> ((fitted t.parties t.f l >>= fun c => pure (F c)) >>= loadTail t key word told))).2 =
      .done (some p)) : p.image = fun τ => (told τ).map fun x (k : Fin (6 * 256)) =>
        (word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded t x 0) k := by
  cases hf : fit G.point t.parties t.f l with
  | none => simp only [fitted, hf, Option.elim] at h; cases h
  | some c => rw [fitted_some hf] at h; cases h; rfl

theorem pool_image (g : Oracles) {key : KeyInfo} {w' : World (trio 1)} {sM : State (trio 1)}
    (hbase : BatchBase (w', (sM, false)) key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') (j : Party (trio 1)) {p : ReadyBatch}
    (hp : lq g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2 j = .done (some p)) :
    p.image = fun τ => ((κ' j).revealed τ).map fun x (k : Fin (6 * 256)) =>
      (((D (tb key) T' δ' batchReplies N').reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded (tb key) x 0) k := by
  obtain ⟨A, hone⟩ := load_one planned g key w' sM hbase T' δ' N' κ' hbe
  obtain ⟨c, k, -, -, h1, hk⟩ := hone j
  rw [lq_succ_of_fly g _ _ _ _ h1, hk] at hp
  exact tail_image g _ key _ _ _ _ hp

theorem ready_more {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') :
    ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
      (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ z.2.1.sessions = [] ∧
      (D (tb key) T' δ' batchReplies N').past <:+ D₀.past ∧ (∀ j, runAt (tb key) T' δ' batchReplies N' j ∈ z.1.runs) ∧
      z.1.tables.lookup (rid₀ (tb key) T' δ' batchReplies) = some T' ∧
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
  obtain ⟨ys, w₂, hp₂, hw₂, hlen₂, -⟩ := early_pathN g (tb key) T' δ' batchReplies pins hbe.dith (by rfl) hok hbe.long hbe.calm κ'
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
    hw₂.table (.inl (by have := hbe.long; omega)),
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
end MoulinHelped.Witness.More
