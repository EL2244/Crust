import MoulinHelped.Witness.Correct.FullReady
open Common MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)

theorem trio_many (key : KeyInfo) : (tb key).f + 1 ≤ #(tb key).parties := by
  rw [tb_f]; show 1 + 1 ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; simp [trio]
theorem load_d (g : Oracles) (key : KeyInfo) (own : Party (trio 1) → OutputShares) (D₀ : Transcript (trio 1)) (told : Party (trio 1) → ℕ → Option (ℕ → Moulin.Fp))
    {A : ℕ → Vals} (hA : ∀ j, own j .key - own j .keyMask = curve 1 A ((trio 1).point j)) (j : Party (trio 1)) {p : ReadyBatch}
    (hp : lq g (tb key) univ own (fun j => batchQ (tb key) key D₀ (told j) j) 2 j = .done (some p)) :
    p.maskedKey = fun k => (cut (2816, 0) (A 0) k).1 := by
  generalize hq : (fun j => batchQ (tb key) key D₀ (told j) j) = q₀ at hp
  choose F K hFK hFs hFb hFk using fun i => batchQ_shape (tb key) key D₀ (told i) i
  have h0 : ∀ i, lq g (tb key) univ own q₀ 0 i = .send (F i) (K i) := fun i => lq_zero_of_fly g _ _ _ _ (by rw [← hq]; exact hFK i)
  have hs : lateSpread univ (lq g (tb key) univ own q₀ 0) := ⟨j, mem_univ _, F j, K j, h0 j, hFs j⟩
  have hL : ∀ j i, lateGot (tb key) univ own (lq g (tb key) univ own q₀ 0) j i =
      codeword 1 (cut (2816, 0) (curve 1 A ((trio 1).point i))) ((trio 1).point j) := fun j i => by
    simp only [lateGot, if_pos hs, lateView, honest, formReply, decide_eq_true hs, if_true, h0 i, hFb i]
    rw [hA i, tb_f]
  choose c hc using fun j => fit_of_curve (x := (trio 1).point) (s := (tb key).parties) (f := (tb key).f)
    (l := lateGot (tb key) univ own (lq g (tb key) univ own q₀ 0) j) (c := fun m => codeword 1 (cut (2816, 0) (A m)) ((trio 1).point j))
    fun i _ => by rw [hL j i, symbols_curve, tb_f]
  choose k hk hk2 using fun j => spreadRest_fly (tb key) j (2816, 0) (c j) (loadTail (tb key) key (D₀.reply 4).word (told j))
  have h1 : ∀ j, lq g (tb key) univ own q₀ 1 j = .send (listSent (tb key) j (2816, 0) (c j)) fun r l => some <$> k j r l := fun j => by
    rw [lq_succ_of_fly g _ _ _ _ (h0 j), hFk j, fitted_some (hc j)]
    show (servedLog g (some <$> (spreadRest (tb key) j (2816, 0) 0 (c j) >>= loadTail (tb key) key (D₀.reply 4).word (told j)))).2 = _
    rw [hk]; rfl
  have ns : ¬ lateSpread univ (lq g (tb key) univ own q₀ 1) := by
    rintro ⟨i, -, m, k', hm, hs⟩
    rw [h1 i] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [listSent])
  have c0 : ∀ i, c i 0 = codeword (tb key).f (cut (2816, 0) (A 0)) ((trio 1).point i) := fun i =>
    spread_own trio_point_inj (fun a _ => trio_point_le a) (hc i) subset_rfl (trio_many key) (2816, 0) A _ fun j' _ => by rw [hL i j', tb_f]
  have hL2 : ∀ i ∈ (tb key).parties, lateGot (tb key) univ own (lq g (tb key) univ own q₀ 1) j i =
      cat (ceilDiv 2816 ((tb key).f + 1), ceilDiv 0 ((tb key).f + 1)) (codeword (tb key).f (cut (2816, 0) (A 0)) ((trio 1).point i))
        (curve (tb key).f (fun _ => 0) ((trio 1).point i)) := fun i hi => by
    simp only [lateGot, if_neg ns, lateView, honest, formReply, decide_eq_false ns, h1 i, listSent, c0 i, curve_zero_vals]
    simp [hi]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve (x := (trio 1).point) fun i hi => (hL2 i hi).trans (by rw [symbols_eq, cat_curve])
  have e := (spread_list trio_point_inj (fun a _ => trio_point_le a) hc₂ subset_rfl (trio_many key) (2816, 0) _ _ hL2).1
  rw [lq_succ_of_fly g _ _ _ _ (h1 j), hk2] at hp
  rw [tail_d g _ key _ _ _ _ hp, hc₂]
  funext n
  refine (congrArg (fun v => (v n).1) e).trans ?_
  simp only [cut]; split_ifs <;> rfl

theorem ready_keyed {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') :
    ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
      (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ z.2.1.sessions = [] ∧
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
    fun A hA j => load_d g key _ _ _ (fun i => by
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
end MoulinHelped.Witness.Keyed
