import MoulinHelped.Adaptive.Witness.EarlyRuns
import MoulinHelped.Witness.NonzeroKey.Phase
import MoulinHelped.Witness.NonzeroKey.Ready
/-! # A ready batch of the static game with all its shares and tags, and the replies of a phase -/
open Common MoulinMajority.Check MoulinHelped.Approvals MoulinHelped.Approvals.Core
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Across
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)

theorem ready_alone {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ}
    {κ' : Party (trio 1) → PrepResult (trio 1)} (hbe : BatchEarly key T' δ' batchReplies N' κ') :
    ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
      (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ (∃ xs, PathN g Play.init xs z) ∧
      (∃ K M, Cut g (tb key) K M z (rid₀ (tb key) T' δ' batchReplies) T' ∧ M.2.1.stored = z.2.1.stored) ∧
      (∀ x ∈ z.2.1.stored, x.2.2 = shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd x.1)) ∧
      (∀ τ ∈ z.2.1.tags, τ.2.1.task = tb key → τ.2.1.past.length ≤ D₀.past.length) ∧ z.2.1.sessions = [] ∧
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
  obtain ⟨xs, w', sM, hp, hlen, hruns, hst, hrep, hfit, hfrom, idle, -⟩ := key_cut he hl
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
  obtain ⟨ys, w₂, mid, hp₂, hw₂, hlen₂, hpass, cut⟩ := early_cut g (tb key) T' δ' batchReplies (trio_ok 1) hbe.dith (by rfl) hok hbe.calm κ'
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
    (by rw [hold]; exact hen) ⟨_, hp⟩ idle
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
  obtain ⟨zs, sF, hp₃, hsF, hx₃⟩ := rounds_at g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM)
    (fun j => (entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).runNo) (D (tb key) T' δ' batchReplies N')
    (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) (by rfl)
    (fun j => sM.runs.length + j.val) (fun a _ b _ h => Fin.ext (by simpa using h)) hbl.calm w₂ false 2 0 _ (by omega) hs0
  have hpath := PathN.append g hp₂ hp₃
  have hall := PathN.append g hp hpath
  choose p hpd using hbl.ends
  have hl₂ : (late (w₂, enterAll T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM (univ.sort (· ≤ ·)) sM)).map (·.2.task) =
      (late (w', sM)).map (·.2.task) ++ [tb key, tb key, tb key] := by
    simp only [late]
    rw [hruns1]
    simp only [List.map_append, List.map_map, Fin.sort_univ]
    congr 1
  obtain ⟨same, tasks⟩ := batch_rounds (trio_ok 1) hp₃.1 (inv_reached (trio_ok 1) ⟨_, (PathN.append g hp hp₂).1⟩) fun x hx => by
    obtain ⟨j, -, r, p, rfl⟩ := hx₃ x hx
    refine ⟨_, r, p, tb key, rfl, ?_, fun _ _ => id⟩
    have := j.2
    rw [hl₂, List.getElem?_append_right (by simp [late])]
    simp only [late, List.length_map, Nat.add_sub_cancel_left]
    obtain ⟨_ | _ | _ | n, h⟩ := j
    exacts [rfl, rfl, rfl, by simp [trio] at h; omega]
  have short : ∀ τ ∈ sF.tags, τ.2.1.task = tb key → τ.2.1.past.length ≤
      (Dl g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM) (D (tb key) T' δ' batchReplies N')
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2).past.length := fun τ m e => by
    obtain ⟨b, mb, -, e₂, e₃⟩ := (traced (trio_ok 1) hall.1).1 τ m
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mb
    have hi' : ((late (w₂, sF)).map (·.2.task))[i]? = some (tb key) := by rw [List.getElem?_map, hi, Option.map_some, e₂, e]
    rw [show (late (w₂, sF)).map (·.2.task) = _ from tasks, hl₂] at hi'
    by_cases c : i < sM.runs.length
    · rw [List.getElem?_append_left (by simpa [late] using c), List.getElem?_map, Option.map_eq_some_iff] at hi'
      obtain ⟨b', hb', e'⟩ := hi'
      obtain ⟨a, ma, ea⟩ := (traced (trio_ok 1) hp.1).2 b' (List.mem_of_getElem? hb')
      obtain ⟨a', ma', rfl⟩ := List.mem_map.1 ma
      rw [e', (hruns a' ma').1] at ea; cases ea
    · have l := (List.getElem?_eq_some_iff.1 hi').1
      replace l : i < sM.runs.length + 3 := by simpa [late] using l
      have hj := hsF.runs ⟨i - sM.runs.length, show _ < 3 by omega⟩ (mem_univ _)
      simp only [notMem_empty, if_false, zero_add] at hj
      rw [show sM.runs.length + (i - sM.runs.length) = i by omega] at hj
      simp only [late, List.getElem?_map, hj, Option.map_some, Option.some.injEq] at hi
      rw [← hi] at e₃
      exact (lrun_seat g (tb key) univ _ _ _ _ 2 _).2.2 ▸ e₃.length_le
  refine ⟨(w₂, (sF, false)), fun j => sM.runs.length + j.val,
    fun j => ((entryAt (tb key) T' δ' batchReplies w'.committed (N' - 1) j (κ' j)).runNo, update (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM j) .part
      (depositShare (D (tb key) T' δ' batchReplies N').task j (p j) (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM j))), p,
    Dl g (tb key) univ (keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM) (D (tb key) T' δ' batchReplies N')
      (fun j => batchQ (tb key) key (D (tb key) T' δ' batchReplies N') (κ' j).revealed j) 2,
    ⟨⟨_, hall.1⟩, hkey, ?_, ?_, ?_, fun j => ?_, fun j => pool_key g key _ _ _ _ _ _ _ _ j _ (hpd j), ?_,
      fun a b h => Fin.ext (by simpa using h)⟩, ⟨_, hall⟩,
    ⟨_, mid, cut.more hp₃ rfl, by rw [cut.same]; exact (Eq.trans same hr1).symm⟩, fun x hx => hfrom x (hr1 ▸ (show sF.stored = _ from same) ▸ hx), short,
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
    have e₀ : keepB T' δ' batchReplies univ key 4 w'.committed (N' - 1) κ' sM j .key = MoulinMajority.cut (2944, 1280) y := by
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
theorem phase_replies (n : ℕ) (hn : n ≤ 5) (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) {P : Pick} (hgo : ∀ j, GoesAt g own p D₀ m P j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧ RepliesAt univ (fun j => base + j.val) xs ∧
      (∃ ya yb sm, xs = ya ++ yb ∧ PathN g (w, (s, b)) ya (w, (sm, b)) ∧ PathN g (w, (sm, b)) yb (w, (s', b)) ∧ KeepsW s sm ∧ ∀ j, ∃ a ∈ sm.runs, a.party = j ∧
        a.own.2 = (own j).2 ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop n = (waveDg D₀ [0] m).past ∧ a.log.length = n + 1) ∧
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
  have rounds := rounds_atW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b
  obtain ⟨ya, sm, pa, hm, ka, xa⟩ := rounds n 0 s (by omega) h0
  obtain ⟨yb, s', pb, hs', kb, xb⟩ := rounds (5 - n) (0 + n) sm (by omega) hm
  rw [show 0 + n + (5 - n) = 0 + 5 by omega] at hs'
  have mid (j) : ∃ a ∈ sm.runs, a.party = j ∧ a.own.2 = (own j).2 ∧ a.transcript.task = D₀.task ∧
      a.transcript.past.drop n = (waveDg D₀ [0] m).past ∧ a.log.length = n + 1 := by
    have hr := hm.runs j (mem_univ _)
    simp only [notMem_empty, if_false, zero_add] at hr
    obtain ⟨e₁, e₂, e₃⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m) n j
    refine ⟨_, List.mem_of_getElem? hr, e₁, by obtain ⟨f, k, h⟩ := hfly n hn j; rw [lrunW_own g D₀.task univ _ _ _ _ h], by rw [e₃, DlW_t]; rfl, ?_, lrunW_log g D₀.task univ _ _ _ _ j n fun i hi => hfly i (by omega) j⟩
    rw [e₃]; clear hr e₁ e₂ e₃ hm pa pb ka kb xa xb hs'
    interval_cases n <;> rfl
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨-, -, -, d4, -, -, -, -, e4, acc⟩ := hgo j₀
  refine ⟨_, s', PathN.append g pa pb, ka.trans kb, xa.append xb, ⟨ya, yb, sm, rfl, pa, pb, ka, mid⟩, _, d4, e4, acc, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a4⟩ := hgo j
  have hl : liveW g D₀.task (p j) [0] (muAt g (p j) m) c2 ≠ [] := by rw [liveW_of _ pk]; simp
  have tk := takenW_of _ pk a4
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
    rw [chalW_of _ pk]
end MoulinHelped.Witness.Across
