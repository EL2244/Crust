import MoulinHelped.Fallback.Witness.Deposit
import MoulinHelped.Fallback.Witness.SignsInFour
import MoulinHelped.Proof.Correct.Nonce
import MoulinHelped.Witness.Fast.ReadySetup
/-! The run in which two honest signers sign in four rounds beside an honest helper. -/
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.CoordinatorWitness MoulinHelped.Fast.Witness
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)

abbrev hSize : Size := ⟨4, 0, 0, {1, 2}⟩
def hSeats : List (Party duo0) := List.finRange 3
def hLead : Party duo0 := ⟨0, by decide⟩
def hAide : Party duo0 := ⟨2, by decide⟩
theorem hSeats_all : hSeats.toFinset = univ := eq_univ_of_forall fun j => List.mem_toFinset.2 (List.mem_finRange j)
theorem pick_duo (z : Search duo0) : ({} : Selector duo0).pick 0 z = ({ allowed := hSeats }, some (hLead :: hSeats.tail)) := by
  rw [Ablation.Judge.pick_start Ablation.Judge.pickPlain z 0 (by rw [duo0_on0]; decide), duo0_on0, Fin.sort_univ]
  rfl
theorem chosen_duo : chosenSigners (G := duo0) 0 (hLead :: hSeats.tail) ∅ = {1, 2} := by unfold chosenSigners; rw [if_neg (by decide)]; decide
/-- With challenge 0 and constant shares of the test's values, the verdict is 1. -/
theorem verdict_one {G : Setup} (hG : G.Ok) {t : Task G} (ht : t.Ok) (h0 : t.receivers = ∅) {v : Correct.Phase G} (hv : v.d.task = t) (hτ : v.τ = 0) {k c o}
    (a : ∀ j, (o j (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp)) (b : ∀ j k, (o j (.noise 0) (1 + k)).1 = hotOf 0 k) : Fallback.hiddenVerdict v ⟨k, c, 0⟩ o = 1 := by
  have tot (k) (y : Moulin.Fp) (h : ∀ j, (o j (.noise 0) k).1 = y) : (secretOf t.parties t.f o (.noise 0) k).1 = y := by
    obtain ⟨h1, h2, -⟩ := Correct.total_fst hG ht h0 o (.noise 0) k
    rw [h1, sum_congr rfl fun j _ => by rw [h j], ← sum_mul, h2, one_mul]
  have ha : Admitted t.row ((2 ^ 41 : ℕ) : Moulin.Fp) 0 := by
    have := Chain.accepts0 (G.params t.committee)
    rwa [Accepts, ZMod.val_zero, Nat.zero_div] at this
  simp only [Fallback.hiddenVerdict, hv, hτ]
  rw [gvPoint_zero, tot 0 _ a, sum_congr rfl fun j _ => tot _ _ fun i => b i j, sum_eq_single 0]
  · simp [hotOf]
  · intro j _ h; simp [hotOf, Ne.symm h]
  · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
set_option maxHeartbeats 800000 in
theorem beside_helper (lim : ℕ) (linked : Bool) (short : Fallback.allows lim [] [] 1 linked = 1) : Fallback.Witness.SignsBesideHelper lim linked := by
  set g : Oracles := Chain.table
  obtain ⟨δ₀, hδ₀⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task duo0, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact duo0_on0
  have hok₀ : t₀.Ok := ht₀ ▸ mk0D_ok
  have all {t : Task duo0} (h : t.parties = univ) : hon t = univ := by rw [hon, h]; exact sdiff_empty
  obtain ⟨T₀, hT₀⟩ := key_table duo0_ok t₀ hok₀ (by rw [ht₀]; rfl) δ₀ (by rw [ht₀]; rfl)
  obtain ⟨xs₀, n₀, key, w, s, hp, hk⟩ := Wit.keyN_at duo0_ok t₀ ht₀ hok₀ (by rw [all hall₀]; exact ⟨hLead, mem_univ _⟩)
    (by rw [all hall₀]; decide) (by decide) hδ₀ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  let t : Task duo0 := .batch univ key hSize
  have hh : hon t = hon t₀ := by rw [hon, hon, hall₀]; rfl
  have yes (j) : j ∈ hon t := mem_sdiff.2 ⟨mem_univ j, notMem_empty j⟩
  have ne : (hon t).Nonempty := ⟨hLead, yes _⟩
  have hf : ∀ t : Task duo0, t.f = 1 := fun _ => rfl
  have hok : t.Ok := ⟨by show univ ⊆ duo0.members key.committee; rw [hkey, duo0_on0], ⟨hLead, mem_univ _⟩,
    ⟨by show duo0.minBatch key.committee ≤ _; rw [hkey]; decide, by show _ = duo0.threshold key.committee; rw [hkey]; rfl, by show ∀ x ∈ ({1, 2} : Finset ℕ), _; decide⟩, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨u, -, hin, hon'⟩ := hk.line
  have hsh : ∀ j ∈ hon t, s.share t j = some (curve t.f u (duo0.point j)) := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j (hh ▸ hj), by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have h1 := List.find?_some hy
    simp only [decide_eq_true_eq] at h1
    simp only [State.share, t, Task.parties, mem_univ, if_true, hy, Option.map_some, (hon' y (List.mem_of_find?_eq_some hy)).2, h1.1, hf]
  let δ : Row → ℕ → Pair := fun _ => 0
  obtain ⟨T, r, N, κ, hF, ⟨⟨x, hx, hx0⟩, zero, late, z₂, wd⟩, hline⟩ := follows_plain (δ := δ) duo0_ok g hok rfl rfl ne rfl rfl (More.slot t w.runs.length)
  obtain ⟨E, hE⟩ := hline fun m => cut (2944, 1280) (u m)
  have long := (Later.stage_length ((member_done (t := t) rfl).1 ((hF (fun k => saying key fun j => .sent (sentAfter t T δ r (k - 2) j))
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩).done hLead))).2 rfl
  rw [List.length_map, L_length] at long
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let D₀ := D t T δ r (n + 1)
  let own (j) : OutputShares := if j ∈ hon t then keepB T δ r univ key hSize w.committed n (fun _ => κ) s j else Pi.single .key (curve t.f E (duo0.point j))
  have P0 : ∀ y ∈ w.committed, y.2 = 0 := fun y hy => by rw [hk.passed, List.mem_singleton] at hy; rw [hy]
  have apart := (hF (fun k => saying key fun j => .sent (sentAfter t T δ r (k - 2) j)) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩).apart
  obtain ⟨F, k, F', k', p, c₀, c₁, calm, s0, s1, hc₀, hc₁, v⟩ := load_values duo0_ok g hok rfl ne (by rw [hf]; exact (by decide : 1 + 1 ≤ #(univ : Finset (Fin 3)))) key D₀ κ.revealed (own := own) (K := E) fun j => by
    simp only [own]
    split_ifs with hj
    · rw [← hE j hj, cut_cut]
      simp only [keepB, entryAt, passed_zero P0, t]
      simp [show s.share (.batch univ key hSize) j = _ from hsh j hj, cut_line]
      erw [own_ge_twoC t T δ r apart (show 2 ≤ n + 1 by omega) j]
    · simp
  let no (j) := (entryAt t T δ r w.committed n j κ).runNo
  let R (j) := lrun g t (hon t) own no D₀ (fun j => batchQ t key D₀ κ.revealed j) 2 j
  let r₀ : Broadcast duo0 := { sum := 0 }
  let ch (j) := chOf (pickAt g t.row (p j).A (muOf g (p j) []) (tildes (p j) [0] r₀.sum))
  let lv (j) := [0].filter (ch j · ≠ none)
  let f₂ (j) := sentGv t (p j).maskedKey (ch j) [0] (lv j) r₀.sum
  let second (j) : Vals := if j ∈ t.signers then (f₂ j).shown (formed (heardRun (shortRun (R j) [0] []) r₀).transcript j (R j).own.2 (f₂ j) 0) else 0
  let r₂ : Broadcast duo0 := { sum := ∑ j ∈ t.signers, second j + ((f₂ hLead).body 0).sum }
  let A : ℕ → CorruptReply duo0 := fun e => { saying key (fun j => .sent (sentAfter t T δ r (e - 2) j)) with
    request := some ([0], []), mute := if e = n + 6 ∧ ¬ linked then {hAide} else ∅ }
  have mu (e) (h : e ≠ n + 6) : (A e).mute = ∅ := if_neg fun u => h u.1
  have named (e) : (A e).signers = ∅ := rfl
  have Fo := hF A fun e he => ⟨mu _ (by omega), rfl, rfl, rfl⟩
  let xs := xs₀.filter fun x => !StartsBatch x
  have hpath : Path Task.plan g Play.init xs (w, (s, false)) := path_filter hp.1 fun b hb S key K e => by rw [hruns b hb] at e; cases e
  obtain ⟨h₁, v₁, c', m₁, w₁, g₁, ⟨st, fl⟩, hc', half₁, ps₁⟩ := Fo.early2 xs hLead w s rfl
    (fun j hj => by show (s.share t j).isSome = true; rw [hsh j hj]; rfl) (by rw [hk.count, all hall₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, t, Task.cap]]; exact Nat.one_pos) hk.half.named
    (lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, hruns a ha, t] at this) {}
  obtain ⟨y₂, a₂, m₂, w₂, s₂, g₂, C₂, H₂, half₂, rp₂, mt₂, sd₂, lh₂⟩ := gather_enterF own xs A (n + 2) (mu _ (by omega)) rfl Fo.dith hc' (n := n) (by omega) Fo.calm Fo.done half₁ s
    st.view m₁ fun j hj => by rw [ps₁]; exact if_pos hj
  have word₀ : h₁.rounds[3]?.elim 0 (·.2.broadcast.word) = (D₀.reply 4).word := by
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    have e := replies_get t (own' t T δ) r (show 3 < n + 1 by omega)
    simp only [Option.mem_def.1 a, Option.elim_some, b, D₀, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have two : t.signers = (hSeats.take 2).toFinset := by show (Task.batch univ ⟨0, 0, 0, 0, 0⟩ hSize : Task duo0).signers = _; decide
  have one : t.parties \ t.signers = {hAide} := by rw [two]; show univ \ _ = _; decide
  have aide : hAide ∉ t.signers := by rw [two]; decide
  have un : (univ : Finset (Party duo0)) ≠ ∅ := (univ_nonempty_iff.2 ⟨hLead⟩).ne_empty
  have onw {i f k} (e : lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i hLead = .send f k) (u : i < 2) {y} (h : y = (servedW g (k
      (lateView t (hon t) own (lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i)).broadcast
      (lateGot t (hon t) own (lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i) hLead))).2) :
      y = lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) (i + 1) hLead := by
    have e' := lq_succ_of_fly g t _ own _ e
    rw [h, served_log _ fun x k' c => ?_, e']
    rw [← e'] at c
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · cases (v hLead).2.2.2.2.1.symm.trans c
    · cases (v hLead).2.2.2.2.2.2.2.2.1.symm.trans c
  obtain ⟨_, m₃, _, g₃, c₃, s₃, l₃, ρ, rfl, rfl, dep, hc₃, lh₃, rp₃, mt₃⟩ : Can g (More.listed xs A) (Fallback.seenAfterCommit t hLead univ
      (openMaskedKey t hLead key (D₀.reply 4).word κ.revealed) v₁ (fun j => move (.reply (c' j) v₁.broadcast (v₁.priv j))) true false c' none) m₁ ((n + 3 : ℕ), (w₁, s))
      fun y σ => ∃ c s' l ρ, y = .inr (some (p hLead), c, l ++ [ρ]) ∧ σ = ((n + 6 : ℕ), (w₂, s')) ∧ (ρ.messages hAide).sum = depositShare t hAide (p hAide) (own hAide) ∧
        (∀ j ∈ hon t, c j = More.slot t s.runs.length j) ∧ LHalf g t (hon t) own (fun j => (entryAt t T δ r w₁.committed n j κ).runNo) D₀
          (fun j => batchQ t key D₀ κ.revealed j) (More.slot t s.runs.length) 2 ∅ s' ∧ s₂.reports ⊆ s'.reports ∧ (s'.attemptsSpent, s'.fast) = (s₂.attemptsSpent, s₂.fast) := by
    refine seen_stepC (φ := some) (H := hon t) t hLead ⟨rfl, rfl⟩ ((congrArg Prod.snd (served_map _ _)).symm.trans rfl) (fun j => (v j).1)
      (fun j => (H₂ j (yes j)).1.1 _ _ (v j).1)
      (iff_of_true (v _).2.1 s0) ((v _).2.2.2.1 ▸ un) g₂ (fun _ => (if_pos (v hLead).2.1).symm) nofun ((if_pos (v hLead).2.2.1).trans hc₀) fun p₁ v₂ ρ₀ e₁ u₁ => ?_
    rw [if_pos (v hLead).2.1, if_pos rfl]
    obtain ⟨y₃, a₃, m₃, s₃, g₃, lh₃, -, H₃, rp₃, mt₃⟩ := gather_nextF t own _ D₀ _ xs A (n + 3) (mu _ (by omega)) (slot_inj t _) (by omega : 0 < 2) calm lh₂ e₁
      (c := fun j => (a₂ j).2) (fun j hj => (H₂ j hj).2) w₂ m₂
    obtain ⟨G₁, hG₁⟩ : ∃ G₁, (if (F' hLead).lists then fit duo0.point t.parties t.f (fun j => ((F' j).body (own j)).entry j) else some 0) = some G₁ := by
      split_ifs; exacts [⟨_, hc₁⟩, ⟨_, rfl⟩]
    refine seen_stepC (φ := some) (H := hon t) t hLead ⟨rfl, rfl⟩ (onw (v _).1 (by omega) u₁) (fun j => (v j).2.2.2.2.1)
      (fun j => (H₃ j (yes j)).1 _ _ (v j).2.2.2.2.1)
      (iff_of_false (by simp [(v hLead).2.2.2.2.2.1]) s1) ((v _).2.2.2.2.2.2.1 ▸ un) g₃ (fun _ => (if_neg (by simp [(v hLead).2.2.2.2.2.1])).symm)
      (fun d hd j => by cases hd; exact (v j).2.2.2.2.2.2.2.1) hG₁ fun p₂ v₃ ρ₁ e₂ u₂ => ?_
    obtain ⟨y₄, a₄, m₄, s₄, g₄, lh₄, H₄, rp₄, mt₄⟩ := gather_lastF t own _ D₀ _ xs A (n + 4) (mu _ (by omega)) (slot_inj t _) (by omega : 1 < 2) calm lh₃ e₂
      (c := fun j => (a₂ j).2) (fun j hj => (H₂ j hj).2) w₂ m₃ (p := p) (fun j _ => (v j).2.2.2.2.2.2.2.2.1) rfl
    refine seen_served t hLead p₂ ?_
    obtain ⟨p', e', h'⟩ := map_done ((onw (v _).2.2.2.2.1 (by omega) u₂).trans (v _).2.2.2.2.2.2.2.2.1)
    cases h'
    refine ⟨_, m₄, _, e' ▸ seen_done t hLead _ g₄ (fun j _ i' => ?_) fun j u => ⟨_, (H₄ j (yes j)).trans (if_neg (mem_sdiff.1 u).2)⟩, _, s₄, [ρ₀, ρ₁], _, rfl, rfl, ?_,
      fun j hj => (H₂ j hj).2, lh₄, fun _ u => rp₄ (rp₃ u), mt₄.trans mt₃⟩
    · show (y₄ hAide).body.sum = _
      rw [H₄ _ (yes _), if_neg aide]; rfl
    · rw [H₄ j (yes j)]; split_ifs <;> nofun
  rw [ps₁] at lh₃
  have sub (j) : j ∈ hon (t.among t.signers) ↔ j ∈ t.signers := mem_sdiff.trans (and_iff_left (notMem_empty j))
  have inj₃ : Set.InjOn c₃ (hon t) := fun a ha b hb e => slot_inj t _ ha hb (by rwa [← hc₃ a ha, ← hc₃ b hb])
  have seat (j) := lrun_seat g t (hon t) own no D₀ (fun j => batchQ t key D₀ κ.revealed j) 2 j
  have tk (j) : (R j).transcript.task = t := by rw [(seat j).2.2]; rfl
  have spent₃ : s₃.attemptsSpent = 0 := ((congrArg Prod.fst mt₃).trans mt₂).trans (Wit.PathW.met _ hp)
  have side₃ : s₃.fast = {} := ((congrArg Prod.snd mt₃).trans sd₂).trans (side_pathN duo0_ok hp ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl)
  have pad (e j) : Fallback.sharedPad t (A e) j = 0 := if_pos (disjoint_empty_right _)
  let bs : Fallback.BatchSeen duo0 := ⟨t, key, h₁, l₃ ++ [ρ], κ.revealed⟩
  have img₀ (j) : (p j).image 0 ≠ none := (v j).2.2.2.2.2.2.2.2.2 0 (by rw [hx]; rfl)
  have out (j) (y : Output) (a : y ≠ .key) : own j y = κ.out j (own' t T δ j) y := by
    have e : own j y = (κ.out j (own' t T δ j) + Pi.single (M := fun _ => Vals) Output.pad 0) y := by
      simp only [own, if_pos (yes j), keepB, entryAt, passed_zero P0, update_of_ne a, Pi.zero_apply, add_zero]
      erw [own_ge_twoC t T δ r apart (show 2 ≤ n + 1 by omega) j, late]
    simpa only [Pi.single_zero, add_zero] using e
  have ready (j) : (R j).own.2 = update (own j) .part (depositShare t j (p j) (own j)) :=
    congrArg Prod.snd (lrun_ready (fun i u => let ⟨f, k, e, _⟩ := calm.fly i u j (yes j); ⟨f, k, e⟩) (v j).2.2.2.2.2.2.2.2.1)
  have dep0 (j) : depositShare t j (p j) (own j) = 0 := by
    rw [depositShare, deposited_zero _ ((out j .macKeys nofun).trans (zero j).1), (out j .pad nofun).trans (zero j).2.2.1, smul_zero, add_zero]
    funext k; simp [MoulinMajority.cut]
  have held : bs.held = 0 := funext fun x => by
    show (if x = .part then ∑ j ∈ t.parties \ t.signers, (l₃ ++ [ρ]).getLast?.elim 0 fun r => (r.messages j).sum else 0) = _
    rw [one, sum_singleton, List.getLast?_concat, Option.elim_some, dep, dep0, ite_self]; rfl
  have nil (j) (y : Output) (hy : y = .macKeys ∨ y = .nonce 0 ∨ y = .part) : additiveShares t j (R j).own.2 y = 0 := by
    refine shares_zero t j ?_
    rw [ready]
    rcases hy with rfl | rfl | rfl
    · exact (update_of_ne (by nofun) _ _).trans ((out j .macKeys nofun).trans (zero j).1)
    · exact (update_of_ne (by nofun) _ _).trans ((out j (.nonce 0) nofun).trans (zero j).2.1)
    · rw [update_self, dep0]
  have held₃ (j) : s₃.runs[c₃ j]? = some (R j) := hc₃ j (yes j) ▸ lh₃.runs j (yes j)
  have res (j) : (R j).result = some (some (p j)) := by simp only [R, lrun, (v j).2.2.2.2.2.2.2.2.1]; rfl
  have pz (d : Transcript duo0) (j) : padZero d j = 0 := by simp [padZero, padOver, Witness.nth_zero']
  have c0 (j τ) : (ch j τ).getD 0 = 0 := by simp only [ch]; rw [chOf_zero g fun _ => rfl, zeroPick]; split_ifs <;> rfl
  have h₀₁ : ((sentW (G := duo0) (p hLead).A [0] ((p hLead).on [0])).body 0).sum = 0 := Fast.Witness.sentW_zero _ _ _ _ fun _ _ => rfl
  have h₀₃ : ((sentAcc t hLead (ch hLead) (lv hLead) r₂.sum).body 0).sum = 0 := Fast.Witness.sentAcc_zero _ _ _ _ _ _ rfl rfl
  have h₀₄ : ((sentShut t hLead (ch hLead) (lv hLead) r₂.sum r₀.sum).body 0).sum = 0 :=
    Fast.Witness.sentShut_zero _ _ _ _ _ _ _ rfl rfl (fun _ _ => rfl) fun τ _ => c0 _ τ
  have plain {d : Transcript duo0} (hd : d.task = t) (j) (f : Outgoing duo0 OutputShares) (h : (f.body (additiveShares t j (R j).own.2)).sum = 0) :
      formed d j (R j).own.2 f 0 = 0 := by rw [formed, pz, hd, h, add_zero, add_zero]
  obtain ⟨m₄, s₄, g₄, rp₄, -, oth₄, H₄⟩ := short_phase (g := g) t xs A (n + 6) hLead univ 0 (fun j u => (sub j).1 u) (fun _ => rfl) (fun e u => mu e (by omega))
    (fun a _ b _ e => inj₃ (yes a) (yes b) e) (R := R) (p := p) (ts := [0]) [] (Fallback.sharedPad t (A (n + 6))) w₂ s₃ (fun d => by simp only [padsAt, side₃]; rfl)
    (by rw [spent₃]; decide) (by decide) ⟨0, by decide⟩ (fun j _ τ u => List.mem_singleton.1 u ▸ img₀ j) (fun j _ => ⟨held₃ j, (seat j).1, tk j, res j⟩) m₃
    0 second 0 0 r₀ r₂ r₀ (fun j a _ => ⟨rfl, if_neg (mt (sub j).2 a), rfl, rfl⟩) (by rw [h₀₁]; simp [r₀]) rfl (by rw [h₀₃]; simp [r₀])
    (fun j c => (notMem_empty j c).elim) fun j hj => by
      have mac := nil j _ (.inl rfl)
      have non := nil j _ (.inr (.inl rfl))
      have par := nil j _ (.inr (.inr rfl))
      have y₃ := plain (d := (heardRun (heardRun (shortRun (R j) [0] []) r₀) r₂).transcript) (tk j) j (sentAcc t j (ch j) (lv j) r₂.sum)
        (Fast.Witness.sentAcc_zero _ _ _ _ _ _ mac par)
      simp only [pad]
      refine ⟨?_, if_pos ((sub j).1 hj), ?_, ?_, fun k _ => ?_⟩
      · rw [plain (d := (shortRun (R j) [0] []).transcript) (tk j) j _ (Fast.Witness.sentW_zero _ _ _ _ fun τ u => List.mem_singleton.1 u ▸ non)]; exact (shown_zero ..).symm
      · rw [y₃]; exact (shown_zero ..).symm
      · rw [plain (d := (heardRun (heardRun (heardRun (shortRun (R j) [0] []) r₀) r₂) r₀).transcript) (tk j) j _ (Fast.Witness.sentShut_zero _ _ _ _ _ _ _ mac par
          (fun τ u => List.mem_singleton.1 (List.mem_filter.1 u).1 ▸ non) fun τ _ => c0 j τ)]
        exact (shown_zero ..).symm
      · rw [y₃]; exact add_zero _
  let seen : List ((Party duo0 → Vals) × Broadcast duo0 × Vals) := [(0, r₀, ((sentW (G := duo0) (p hLead).A [0] ((p hLead).on [0])).body 0).sum),
    (second, r₂, ((f₂ hLead).body 0).sum), (0, r₀, ((sentAcc t hLead (ch hLead) (lv hLead) r₂.sum).body 0).sum),
    (0, {}, ((sentShut t hLead (ch hLead) (lv hLead) r₂.sum r₀.sum).body 0).sum)]
  have one₄ : fixed g (Fallback.validSignatures (bs.four [0] [] seen)) = .pure 1 := by
    obtain ⟨v₂, e₂⟩ := st.third (by omega)
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    refine counts_one bs rfl rfl hx hx0 (funext fun k => ?_) ⟨y, a, by rw [b]; exact wd⟩ rfl (by rw [h₀₄]; simp)
    simp only [bs, RoundLog.roundingSum, e₂, Option.elim_some, z₂, Pi.zero_apply, Prod.snd_zero, sum_const_zero]
  let M₁ : Fallback.Memory duo0 := { limit := lim, log := [⟨[], true, linked, false, 1, 1, 1⟩], short := [(bs.four [0] [] seen, 1)] }
  have near : decide (Disjoint (A (n + 5 + 1)).mute (t.parties \ t.signers)) = linked := by rw [one]; cases linked <;> simp [A]
  have b₁ : More.Goes g (More.listed xs A) (Fallback.batch hSeats hLead key hSize 1 { limit := lim }) {} ((2 : ℕ), (w, s))
      ((none, true), M₁) m₄ ((n + 11 : ℕ), (w₂, s₄)) := by
    unfold Fallback.batch
    rw [hSeats_all]
    refine g₁.bind ?_
    dsimp only
    rw [st.last, if_pos (show t.slots = 0 from rfl), word₀]
    refine g₃.bind ?_
    dsimp only
    refine goes_short (t := t) (b := bs) (k := 1) (ts' := [0]) (Goes.hear xs A _ _ (n + 5) _) rfl
      ⟨by simp, by simp, fun τ u => List.mem_singleton.1 u ▸ img₀ hLead⟩ (by rw [Fallback.kind, near]; exact short) (by decide) rfl (by rw [held]; exact g₄) one₄ ?_
    have e₁ : Fallback.spent t { limit := lim } (A (n + 5 + 1)) [] 1 [0].length false 1 = M₁.log := by rw [Fallback.spent, near, one]; rfl
    rw [e₁]
    exact Goes.pure _ _ _
  obtain ⟨y₆, a₆, m₆, w₆, g₆, -, H₆, q₆⟩ := gather_cappedC (g := g) xs A (n + 11) (mu _ (by omega)) (yes hLead) (le_antisymm (min_le (yes hLead))
      (Finset.le_min fun _ _ => WithTop.coe_le_coe.2 (Nat.zero_le _))) w₂ s₄
    ⟨runAt t T δ r (n + 1) hLead, List.mem_of_getElem? ((half₂.runs hLead (yes _)).trans (by rw [if_pos (yes _)])), by rw [runAt_dg]; rfl, runAt_seat ..⟩ rfl {} m₄
  have sy₆ (j) : y₆ j = .quiet ∨ y₆ j = .sent {} := H₆ j (yes j)
  obtain ⟨y₇, g₇, f₇⟩ : ∃ y, More.Goes g (More.listed xs A) (coordBeforeCommit t key (t.plan.party t hLead) {} {} 0) m₄ ((n + 12 : ℕ), (w₂, s₄)) (.inl y) m₆
      ((n + 13 : ℕ), (w₆, s₄)) ∧ y.blamed = [] ∧ y.disputes = [] ∧ y.misfit = none ∧ y.silent ≠ [] := by
    obtain ⟨k, e⟩ := member_first t hLead
    rw [e, coordBeforeCommit]
    refine ⟨sortMessages t y₆ ?dd, g₆.bind ?go, List.filter_eq_nil_iff.2 fun j _ => ?names, List.filterMap_eq_nil_iff.2 fun j _ => ?pairs, rfl,
      List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ hLead), by rw [q₆]⟩)⟩
    case go =>
      dsimp only
      rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ hLead), by rw [q₆]⟩)))))]
      exact Goes.pure _ _ _
    all_goals rcases sy₆ j with e | e <;> simp [e]
  have b₂ : More.Goes g (More.listed xs A) (Fallback.batch hSeats hLead key hSize 0 M₁) m₄ ((n + 12 : ℕ), (w₂, s₄)) ((some y₇, false), M₁) m₆ ((n + 13 : ℕ), (w₆, s₄)) := by
    unfold Fallback.batch
    rw [hSeats_all]
    exact g₇.bind (Goes.pure _ _ _)
  obtain ⟨P, S, l₂⟩ : ∃ P S, More.Goes g (More.listed xs A) (Fallback.lifetime key 4 1 { allowed := hSeats } M₁) m₄ ((n + 11 : ℕ), (w₂, s₄))
      ((P, [(S, y₇)]), M₁) m₆ ((n + 13 : ℕ), (w₆, s₄)) := by
    simp only [Fallback.lifetime]
    refine ⟨Selector.note 0 { allowed := hSeats } hSeats y₇, if y₇.misfit.isSome then hSeats else (Selector.widen 0 { allowed := hSeats } hSeats).1,
      (Goes.hear xs A _ _ (n + 10) _).bind ?_⟩
    have again : ({ allowed := hSeats } : Selector duo0).pick 0 (A (n + 10 + 1)).search = ({ allowed := hSeats }, some (hLead :: hSeats.tail)) := by
      rw [Ablation.Judge.pickPlain duo0 0 _ _ rfl rfl rfl rfl (by rw [duo0_on0]; decide), duo0_on0]
      simp only [List.toFinset_nil, sdiff_empty, Fin.sort_univ]; rfl
    rw [hkey, again]
    simp only [named, chosen_duo]
    exact Goes.bind b₂ ((Goes.pure _ _ _).bind (Goes.pure _ _ _))
  have hU : More.Goes g (More.listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← Fallback.lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {} { limit := lim })) {}
      ((0 : ℕ), GameState.init) (key, (P, [(S, y₇)]), M₁) m₆ ((n + 13 : ℕ), (w₆, s₄)) := by
    refine (Goes.hear0 xs A {} (path_walk _ hpath rfl).2).bind (Goes.bind ?_ (Goes.pure _ _ _))
    show More.Goes g _ (Fallback.lifetime key 4 (1 + 1) {} _) _ _ _ _ _
    rw [Fallback.lifetime]
    refine (Goes.hear xs A _ _ 0 _).bind ?_
    rw [hkey, pick_duo]
    simp only [named, chosen_duo]
    exact Goes.bind b₁ (Goes.bind l₂ (Goes.pure _ _ _))
  have hW : Walk g ((Fallback.beside (More.listed xs A) 2 lim ()).serve (host (μR (G := duo0))) GameState.init)
      (((key, P, [(S, y₇)], m₆.missed), M₁), (w₆, s₄)) := by
    have ha := walk_nest (More.listed xs A) _ _ _ _ _ _ _ hU
    unfold Fallback.beside
    exact Under.map (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) ha
  obtain ⟨j₀, hj₀⟩ := hk.holds.1
  let ph := bs.four [0] [] seen
  obtain ⟨wt, dig⟩ : ∃ wt, (ph 0).digits 0 0 = some wt := ⟨_, rfl⟩
  have pk := picks_full (ph 0) (by decide : 0 < 32) dig
  refine ⟨duo0, More.listed xs A, 2, g, _, _, hSeats, hSeats.take 2, ph, duo0_ok, rfl, rfl, passive_listed (filter_starts xs₀) fun x u => hp.2 x (List.mem_filter.1 u).1,
    ⟨Chain.table_mem, hW, j₀, rp₄ ▸ rp₃ (rp₂ ▸ hk.holds.2.1 j₀ hj₀)⟩, rfl, rfl, hSeats_all.symm, two, by decide, fun j u _ => ?_,
    fun y my => List.mem_singleton.1 my ▸ f₇, wt, ⟨least t.row 0 wt 0, take 48 Chain.full, 0⟩, fun j => (R j).own.2, dig, Correct.picked_iff.2 ?_,
    verdict_one duo0_ok hok rfl rfl rfl (fun j => ?_) fun j k => ?_, fun j _ => ?_⟩
  · obtain ⟨-, b, hb, b1, b2, b3⟩ := H₄ j ((sub j).2 (two ▸ List.mem_toFinset.2 u))
    exact ⟨b, List.mem_of_getElem? hb, b1, ⟨_, by rw [b2, hSeats_all]; exact tk j⟩, b3, _, by rw [b2]; rfl, rfl, rfl⟩
  · simp only [Correct.picksAt, Ask.ans] at pk
    rwa [if_pos (by omega), show Chain.table (.a (ph 0).key.rho) = (0 : Mat) from rfl, dig, Option.bind_some] at pk
  · rw [ready, update_of_ne (by nofun), out j (.noise 0) nofun]; exact (zero j).2.2.2.1
  · rw [ready, update_of_ne (by nofun), out j (.noise 0) nofun]; exact (zero j).2.2.2.2 k
  · by_cases u : j ∈ t.signers
    · exact ⟨_, List.mem_of_getElem? (H₄ j ((sub j).2 u)).1, (seat j).1, rfl, tk j, _, rfl⟩
    · exact ⟨_, List.mem_of_getElem? ((oth₄ _ (List.getElem?_eq_some_iff.1 (held₃ j)).1 fun i hi e => u (inj₃ (yes j) (yes i) e ▸ (sub i).1 hi)).trans (held₃ j)),
        (seat j).1, rfl, tk j, _, res j⟩
theorem signsAmongHonest : Fallback.Witness.SignsAmongHonest := beside_helper 2 true rfl
theorem fourPastTheLimit : Fallback.Witness.FourPastTheLimit := beside_helper 0 false rfl
end MoulinHelped.Witness.Beside
