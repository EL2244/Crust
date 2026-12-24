import MoulinHelped.Fallback.Witness.FourStatement
import MoulinHelped.Fallback.Witness.Turns
import MoulinHelped.Proof.Fast.AlgTerms
import MoulinHelped.Witness.Correct.Top
import MoulinHelped.Witness.Fast.VerKeeper
/-! The run in which a four-round phase gives a signature that the coordinator counts. -/
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.CoordinatorWitness MoulinHelped.Fast.Witness
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)

theorem counts_one {G : Setup} (b : Fallback.BatchSeen G) {t : Task G} (ht : b.task = t) (h0 : t.slots = 0) {x} (hx : b.revealed 0 = some x) (hx0 : ∀ k < 2816, x k = 0)
    (sum : b.rounds.roundingSum t = 0) (word : ∃ y ∈ b.rounds.rounds[3]?, y.2.broadcast.word = 0) {m m₁ : Party G → Vals} {r₁ h₁ u u'} {h : Vals} (first : r₁.sum = 0)
    (last : ∑ j ∈ t.signers, m j + h = 0) : fixed Chain.table (Fallback.validSignatures (b.four [0] [] [(m₁, r₁, h₁), u, u', (m, {}, h)])) = .pure 1 := by
  subst ht
  set v := b.four [0] [] [(m₁, r₁, h₁), u, u', (m, {}, h)]
  have a : b.transcript.afterCommit = b.transcript := Transcript.after_plain h0
  obtain ⟨y, hy, hw⟩ := word
  have wd : ((v 0).d.reply 4).word = 0 := by
    have e : (v 0).d.past = (_ :: (b.opening.dropLast.map (·.view.broadcast)).reverse) ++ b.transcript.afterCommit.past := rfl
    rw [Transcript.reply, e, a, Fallback.BatchSeen.transcript, List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hy).1), List.getElem?_map, Option.mem_def.1 hy]
    exact hw
  have img : (v 0).image 0 0 = 0 := funext fun k => by
    simp only [Correct.Phase.image, wd, show (v 0).told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have dig : (v 0).digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (r₁.sum (1536 * 0 + k)).2 + (v 0).image 0 0 k) = _
    rw [img, first]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pub : (b.publicNonce 0).1 = 0 := by
    simp only [Fallback.BatchSeen.publicNonce, sum, hx, Option.getD_some, rounded_zero _ hx0, h0, if_true]
    funext k; simp [both, modq]
  have z (p : Pick) (k) : (v 0).z (Correct.picksAt Chain.table (v 0)) p k = Correct.offset p.k k := by
    show ((((∑ j ∈ b.transcript.afterCommit.task.signers, m j + h) _).1.val : ℕ) : Fq) + Correct.offset _ k + (b.publicNonce 0).1 k = _
    rw [a, pub, show b.transcript.task = b.task from rfl, last]
    simp
  have ok : Fallback.ValidAt Chain.table v 0 := ⟨_, picks_full _ (by decide) dig, _, dig, accepted_zero _ _ _ _ (z _)⟩
  rw [Fallback.valid_count, taken_all b _ (by decide), List.countP_singleton, if_pos (decide_eq_true ⟨by decide, ok⟩)]
set_option maxHeartbeats 800000 in
theorem signsInFour : Fallback.Witness.SignsInFour := by
  set g : Oracles := Chain.table
  obtain ⟨δ₀, hδ₀⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task four, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact four_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨seat0, show seat0 ∈ four.members 0 from four_on0 ▸ mem_univ _⟩, by show 4 ≤ #(four.members 0); rw [four_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := key_table four_ok t₀ hok₀ (by rw [ht₀]; rfl) δ₀ (by rw [ht₀]; rfl)
  obtain ⟨xs₀, n₀, key, w, s, hp, hk⟩ := Wit.keyN_at four_ok t₀ ht₀ hok₀ (card_pos.1 (by rw [four_hon hall₀]; norm_num))
    (by rw [four_hon hall₀]; decide) (by decide) hδ₀ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  let t : Task four := .batch univ key sz4
  have hh : hon t = hon t₀ := by rw [hon, hon, hall₀]; rfl
  have ne : (hon t).Nonempty := card_pos.1 (by rw [four_hon rfl]; norm_num)
  have hf : ∀ t : Task four, t.f = 1 := fun _ => four_f _
  have hok : t.Ok := ⟨by show univ ⊆ four.members key.committee; rw [hkey, four_on0], ⟨seat0, mem_univ _⟩,
    ⟨by show four.minBatch key.committee ≤ _; rw [hkey]; decide, by show _ = four.threshold key.committee; rw [hkey]; rfl, by show ∀ x ∈ ({1, 2, 3, 4} : Finset ℕ), _; decide⟩, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨u, -, hin, hon'⟩ := hk.line
  have hsh : ∀ j ∈ hon t, s.share t j = some (curve t.f u (four.point j)) := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j (hh ▸ hj), by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have h1 := List.find?_some hy
    simp only [decide_eq_true_eq] at h1
    simp only [State.share, t, Task.parties, mem_univ, if_true, hy, Option.map_some, (hon' y (List.mem_of_find?_eq_some hy)).2, h1.1, hf]
  let δ : Row → ℕ → Pair := fun _ => 0
  obtain ⟨T, r, N, κ, hF, ⟨⟨x, hx, hx0⟩, zero, late, z₂, wd⟩, hline⟩ := follows_plain (δ := δ) four_ok g hok rfl rfl ne rfl rfl (More.slot t w.runs.length)
  obtain ⟨E, hE⟩ := hline fun m => cut (2944, 1280) (u m)
  have long := (Later.stage_length ((member_done (t := t) rfl).1 ((hF (fun k => saying key fun j => .sent (sentAfter t T δ r (k - 2) j))
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩).done seat0))).2 rfl
  rw [List.length_map, L_length] at long
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let D₀ := D t T δ r (n + 1)
  let own (j) : OutputShares := if j ∈ hon t then keepB T δ r univ key sz4 w.committed n (fun _ => κ) s j else Pi.single .key (curve t.f E (four.point j))
  have P0 : ∀ y ∈ w.committed, y.2 = 0 := fun y hy => by rw [hk.passed, List.mem_singleton] at hy; rw [hy]
  have apart := (hF (fun k => saying key fun j => .sent (sentAfter t T δ r (k - 2) j)) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩).apart
  obtain ⟨F, k, F', k', p, c₀, c₁, calm, s0, s1, hc₀, hc₁, v⟩ := load_values four_ok g hok rfl ne (by rw [hf]; exact (by decide : 1 + 1 ≤ #(univ : Finset (Fin 4)))) key D₀ κ.revealed (own := own) (K := E) fun j => by
    simp only [own]
    split_ifs with hj
    · rw [← hE j hj, cut_cut]
      simp only [keepB, entryAt, passed_zero P0, t]
      simp [show s.share (.batch univ key sz4) j = _ from hsh j hj, cut_line]
      erw [own_ge_twoC t T δ r apart (show 2 ≤ n + 1 by omega) j]
    · simp
  let no (j) := (entryAt t T δ r w.committed n j κ).runNo
  let R (j) := lrun g t (hon t) own no D₀ (fun j => batchQ t key D₀ κ.revealed j) 2 j
  let r₀ : Broadcast four := { sum := 0 }
  let ch (j) := chOf (pickAt g t.row (p j).A (muOf g (p j) []) (tildes (p j) [0] r₀.sum))
  let lv (j) := [0].filter (ch j · ≠ none)
  let f₂ (j) := sentGv t (p j).maskedKey (ch j) [0] (lv j) r₀.sum
  let second (j) : Vals := if j ∈ four.corrupt then 0 else (f₂ j).shown (formed (heardRun (shortRun (R j) [0] []) r₀).transcript j (R j).own.2 (f₂ j) 0)
  let r₂ : Broadcast four := { sum := ∑ j ∈ t.signers, second j + ((f₂ seat0).body 0).sum }
  let A : ℕ → CorruptReply four := fun e => { saying key (if e < n + 3 then fun j => .sent (sentAfter t T δ r (e - 2) j)
    else if e = n + 3 then fun j => .sent ((F j).body (own j)) else if e = n + 4 then fun j => .sent ((F' j).body (own j))
    else if e = n + 12 then fun _ => .sent {} else fun _ => .sent { sum := 0 }) with request := some ([0], []) }
  have Fo := hF A fun e he => ⟨rfl, rfl, rfl, by simp only [A, saying, if_pos (show e + 2 < n + 3 by omega)]; rfl⟩
  let xs := xs₀.filter fun x => !StartsBatch x
  have hpath : Path Task.plan g Play.init xs (w, (s, false)) := path_filter hp.1 fun b hb S key K e => by rw [hruns b hb] at e; cases e
  obtain ⟨h₁, v₁, c', m₁, w₁, g₁, ⟨st, fl⟩, hc', half₁, ps₁⟩ := Fo.early2 xs seat0 w s rfl
    (fun j hj => by show (s.share t j).isSome = true; rw [hsh j hj]; rfl) (by rw [hk.count, four_hon hall₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, t, Task.cap]]; exact Nat.one_pos) hk.half.named
    (lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, hruns a ha, t] at this) {}
  obtain ⟨y₂, a₂, m₂, w₂, s₂, g₂, C₂, H₂, half₂, rp₂, mt₂, sd₂, lh₂⟩ := gather_enterF own xs A (n + 2) rfl rfl Fo.dith hc' (n := n) (by omega) Fo.calm Fo.done half₁ s
    st.view m₁ fun j hj => by rw [ps₁]; exact if_pos hj
  have split (j) : j ∈ four.corrupt ∨ j ∈ hon t := (mem_union.1 (hon_union t (mem_univ j))).symm
  have said (e) : (A e).said = if e < n + 3 then fun j => .sent (sentAfter t T δ r (e - 2) j) else if e = n + 3 then fun j => .sent ((F j).body (own j))
      else if e = n + 4 then fun j => .sent ((F' j).body (own j)) else if e = n + 12 then fun _ => .sent {} else fun _ => .sent { sum := 0 } := rfl
  have word₀ : h₁.rounds[3]?.elim 0 (·.2.broadcast.word) = (D₀.reply 4).word := by
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    have e := replies_get t (own' t T δ) r (show 3 < n + 1 by omega)
    simp only [Option.mem_def.1 a, Option.elim_some, b, D₀, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have keeps : ∀ j : Party four, j ∈ t.signers := by show ∀ j : Party four, j ∈ (Task.batch univ ⟨0, 0, 0, 0, 0⟩ sz4 : Task four).signers; decide
  have un : (univ : Finset (Party four)) ≠ ∅ := (univ_nonempty_iff.2 ⟨seat0⟩).ne_empty
  have onw {i f k} (e : lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i seat0 = .send f k) (u : i < 2) {y} (h : y = (servedW g (k
      (lateView t (hon t) own (lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i)).broadcast
      (lateGot t (hon t) own (lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i) seat0))).2) :
      y = lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) (i + 1) seat0 := by
    have e' := lq_succ_of_fly g t _ own _ e
    rw [h, served_log _ fun x k' c => ?_, e']
    rw [← e'] at c
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · cases (v seat0).2.2.2.2.1.symm.trans c
    · cases (v seat0).2.2.2.2.2.2.2.2.1.symm.trans c
  obtain ⟨_, m₃, _, g₃, c₃, s₃, rfl, rfl, hc₃, lh₃, rp₃, mt₃⟩ : Can g (More.listed xs A) (coordAfterCommit t seat0 univ (openMaskedKey t seat0 key (D₀.reply 4).word κ.revealed) v₁
      (fun j => move (.reply (c' j) v₁.broadcast (v₁.priv j))) true false c' none) m₁ ((n + 3 : ℕ), (w₁, s)) fun y σ => ∃ c s', y = .inr (some (p seat0), c) ∧
        σ = ((n + 6 : ℕ), (w₂, s')) ∧ (∀ j ∈ hon t, c j = More.slot t s.runs.length j) ∧ LHalf g t (hon t) own (fun j => (entryAt t T δ r w₁.committed n j κ).runNo) D₀
          (fun j => batchQ t key D₀ κ.revealed j) (More.slot t s.runs.length) 2 ∅ s' ∧ s₂.reports ⊆ s'.reports ∧ (s'.attemptsSpent, s'.fast) = (s₂.attemptsSpent, s₂.fast) := by
    refine late_stepC (φ := some) (H := hon t) t seat0 ⟨rfl, rfl⟩ ((congrArg Prod.snd (served_map _ _)).symm.trans rfl) (fun j => (v j).1)
      (fun j => (split j).elim (fun c => (C₂ j c).trans (by rw [said, if_neg (by omega), if_pos rfl])) fun c => (H₂ j c).1.1 _ _ (v j).1)
      (iff_of_true (v _).2.1 s0) ((v _).2.2.2.1 ▸ un) g₂ (fun _ => (if_pos (v seat0).2.1).symm) nofun ((if_pos (v seat0).2.2.1).trans hc₀) fun p₁ v₂ e₁ u₁ => ?_
    rw [if_pos (v seat0).2.1, if_pos rfl]
    obtain ⟨y₃, a₃, m₃, s₃, g₃, lh₃, C₃, H₃, rp₃, mt₃⟩ := gather_nextF t own _ D₀ _ xs A (n + 3) rfl (slot_inj t _) (by omega : 0 < 2) calm lh₂ e₁
      (c := fun j => (a₂ j).2) (fun j hj => (H₂ j hj).2) w₂ m₂
    obtain ⟨G₁, hG₁⟩ : ∃ G₁, (if (F' seat0).lists then fit four.point t.parties t.f (fun j => ((F' j).body (own j)).entry j) else some 0) = some G₁ := by
      split_ifs; exacts [⟨_, hc₁⟩, ⟨_, rfl⟩]
    refine late_stepC (φ := some) (H := hon t) t seat0 ⟨rfl, rfl⟩ (onw (v _).1 (by omega) u₁) (fun j => (v j).2.2.2.2.1)
      (fun j => (split j).elim (fun c => (C₃ j c).trans (by rw [said, if_neg (by omega), if_neg (by omega), if_pos rfl])) fun c => (H₃ j c).1 _ _ (v j).2.2.2.2.1)
      (iff_of_false (by simp [(v seat0).2.2.2.2.2.1]) s1) ((v _).2.2.2.2.2.2.1 ▸ un) g₃ (fun _ => (if_neg (by simp [(v seat0).2.2.2.2.2.1])).symm)
      (fun d hd j => by cases hd; exact (v j).2.2.2.2.2.2.2.1) hG₁ fun p₂ v₃ e₂ u₂ => ?_
    obtain ⟨y₄, a₄, m₄, s₄, g₄, lh₄, C₄, H₄, rp₄, mt₄⟩ := gather_nextF t own _ D₀ _ xs A (n + 4) rfl (slot_inj t _) (by omega : 1 < 2) calm lh₃ e₂
      (c := fun j => (a₂ j).2) (fun j hj => (H₂ j hj).2) w₂ m₃
    refine late_served _ seat0 p₂ ?_
    obtain ⟨p', e', h'⟩ := map_done ((onw (v _).2.2.2.2.1 (by omega) u₂).trans (v _).2.2.2.2.2.2.2.2.1)
    cases h'
    refine ⟨_, m₄, _, e' ▸ Run.late_done _ seat0 _ g₄ (fun j _ i' => ?_) fun j u => ((mem_sdiff.1 u).2 (keeps j)).elim, _, s₄, rfl, rfl, fun j hj => (H₂ j hj).2, lh₄,
      fun _ u => rp₄ (rp₃ u), mt₄.trans mt₃⟩
    rcases split j with c | c
    · rw [C₄ j c, said]; simp
    · exact (H₄ j c).2 _ (v j).2.2.2.2.2.2.2.2.1 i'
  rw [ps₁] at lh₃
  have same : t.among t.signers = t := by
    show Task.batch t.signers key sz4 = _
    rw [eq_univ_of_forall keeps]
  have inj₃ : Set.InjOn c₃ (hon t) := fun a ha b hb e => slot_inj t _ ha hb (by rwa [← hc₃ a ha, ← hc₃ b hb])
  have seat (j) := lrun_seat g t (hon t) own no D₀ (fun j => batchQ t key D₀ κ.revealed j) 2 j
  have tk (j) : (R j).transcript.task = t := by rw [(seat j).2.2]; rfl
  have spent₃ : s₃.attemptsSpent = 0 := ((congrArg Prod.fst mt₃).trans mt₂).trans (Wit.PathW.met _ hp)
  have side₃ : s₃.fast = {} := ((congrArg Prod.snd mt₃).trans sd₂).trans (side_pathN four_ok hp ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl)
  have pad (e j) : Fallback.sharedPad t (A e) j = 0 := if_neg (not_disjoint_iff.2 ⟨seat0, keeps _, (four_C _).2 rfl⟩)
  rw [← Fallback.same_late] at g₃
  obtain ⟨o₃, g₃, e₃⟩ := goes_unmap g₃
  obtain ⟨l₃, rfl⟩ : ∃ l, o₃ = .inr (some (p seat0), c₃, l) := by rcases o₃ with _ | ⟨_, _, l⟩ <;> cases e₃; exact ⟨l, rfl⟩
  let bs : Fallback.BatchSeen four := ⟨t, key, h₁, l₃, κ.revealed⟩
  have none₀ : t.parties \ t.signers = ∅ := by rw [eq_univ_of_forall keeps]; exact sdiff_self
  have held : bs.held = 0 := funext fun x => by
    show (if x = .part then ∑ j ∈ t.parties \ t.signers, _ else 0) = _
    rw [none₀, sum_empty, ite_self]; rfl
  have img₀ (j) : (p j).image 0 ≠ none := (v j).2.2.2.2.2.2.2.2.2 0 (by rw [hx]; rfl)
  have nil (j) (hj : j ∈ hon t) (y : Output) (hy : y = .macKeys ∨ y = .nonce 0 ∨ y = .part) : additiveShares t j (R j).own.2 y = 0 := by
    have e (y : Output) (a : y ≠ .key) : own j y = (κ.out j (own' t T δ j) + Pi.single (M := fun _ => Vals) Output.pad 0) y := by
      simp only [own, if_pos hj, keepB, entryAt, passed_zero P0, update_of_ne a, Pi.zero_apply, add_zero]
      erw [own_ge_twoC t T δ r apart (show 2 ≤ n + 1 by omega) j, late]
    simp only [Pi.single_zero, add_zero] at e
    have o : (R j).own.2 = update (own j) .part (depositShare t j (p j) (own j)) :=
      congrArg Prod.snd (lrun_ready (fun i u => let ⟨f, k, e, _⟩ := calm.fly i u j hj; ⟨f, k, e⟩) (v j).2.2.2.2.2.2.2.2.1)
    refine shares_zero t j ?_
    rw [o]
    rcases hy with rfl | rfl | rfl
    · exact (update_of_ne (by nofun) _ _).trans ((e .macKeys nofun).trans (zero j).1)
    · exact (update_of_ne (by nofun) _ _).trans ((e (.nonce 0) nofun).trans (zero j).2.1)
    · rw [update_self, depositShare, deposited_zero _ ((e .macKeys nofun).trans (zero j).1), (e .pad nofun).trans (zero j).2.2.1, smul_zero, add_zero]
      funext k; simp [MoulinMajority.cut]
  have pz (d : Transcript four) (j) : padZero d j = 0 := by simp [padZero, padOver, Witness.nth_zero']
  have c0 (j τ) : (ch j τ).getD 0 = 0 := by simp only [ch]; rw [chOf_zero g fun _ => rfl, zeroPick]; split_ifs <;> rfl
  have h₀₁ : ((sentW (G := four) (p seat0).A [0] ((p seat0).on [0])).body 0).sum = 0 := Fast.Witness.sentW_zero _ _ _ _ fun _ _ => rfl
  have h₀₃ : ((sentAcc t seat0 (ch seat0) (lv seat0) r₂.sum).body 0).sum = 0 := Fast.Witness.sentAcc_zero _ _ _ _ _ _ rfl rfl
  have h₀₄ : ((sentShut t seat0 (ch seat0) (lv seat0) r₂.sum r₀.sum).body 0).sum = 0 :=
    Fast.Witness.sentShut_zero _ _ _ _ _ _ _ rfl rfl (fun _ _ => rfl) fun τ _ => c0 _ τ
  have plain {d : Transcript four} (hd : d.task = t) (j) (f : Outgoing four OutputShares) (h : (f.body (additiveShares t j (R j).own.2)).sum = 0) :
      formed d j (R j).own.2 f 0 = 0 := by rw [formed, pz, hd, h, add_zero, add_zero]
  obtain ⟨m₄, s₄, g₄, rp₄, -, -, H₄⟩ := short_phase (g := g) t xs A (n + 6) seat0 univ 0 (fun j _ => keeps j) (fun _ => rfl) (fun _ _ => rfl)
    (same.symm ▸ inj₃) (R := R) (p := p) (ts := [0]) [] (Fallback.sharedPad t (A (n + 6))) w₂ s₃ (fun d => by simp only [padsAt, side₃]; rfl) (by rw [spent₃]; decide)
    (by decide) ⟨0, by decide⟩ (fun j _ τ u => List.mem_singleton.1 u ▸ img₀ j)
    (fun j hj => ⟨by rw [same] at hj; exact hc₃ j hj ▸ lh₃.runs j hj, (seat j).1, tk j, by simp only [R, lrun, (v j).2.2.2.2.2.2.2.2.1]; rfl⟩) m₃
    0 second 0 0 r₀ r₂ r₀ (fun j a b => (a (by rw [same]; exact mem_sdiff.2 ⟨mem_univ j, b⟩)).elim) (by rw [h₀₁]; simp [r₀]) rfl (by rw [h₀₃]; simp [r₀])
    (fun j c => ⟨by rw [said]; simp, by rw [said]; simp [second, c], by rw [said]; simp, by rw [said, if_neg (by omega)]; simp⟩) fun j hj => by
      rw [same] at hj
      have mac := nil j hj _ (.inl rfl)
      have non := nil j hj _ (.inr (.inl rfl))
      have par := nil j hj _ (.inr (.inr rfl))
      have y₃ := plain (d := (heardRun (heardRun (shortRun (R j) [0] []) r₀) r₂).transcript) (tk j) j (sentAcc t j (ch j) (lv j) r₂.sum)
        (Fast.Witness.sentAcc_zero _ _ _ _ _ _ mac par)
      simp only [pad]
      refine ⟨?_, if_neg (mem_sdiff.1 hj).2, ?_, ?_, fun k _ => ?_⟩
      · rw [plain (d := (shortRun (R j) [0] []).transcript) (tk j) j _ (Fast.Witness.sentW_zero _ _ _ _ fun τ u => List.mem_singleton.1 u ▸ non)]; exact (shown_zero ..).symm
      · rw [y₃]; exact (shown_zero ..).symm
      · rw [plain (d := (heardRun (heardRun (heardRun (shortRun (R j) [0] []) r₀) r₂) r₀).transcript) (tk j) j _ (Fast.Witness.sentShut_zero _ _ _ _ _ _ _ mac par
          (fun τ u => List.mem_singleton.1 (List.mem_filter.1 u).1 ▸ non) fun τ _ => c0 j τ)]
        exact (shown_zero ..).symm
      · rw [y₃]; exact add_zero _
  rw [same] at H₄
  let seen : List ((Party four → Vals) × Broadcast four × Vals) := [(0, r₀, ((sentW (G := four) (p seat0).A [0] ((p seat0).on [0])).body 0).sum),
    (second, r₂, ((f₂ seat0).body 0).sum), (0, r₀, ((sentAcc t seat0 (ch seat0) (lv seat0) r₂.sum).body 0).sum),
    (0, {}, ((sentShut t seat0 (ch seat0) (lv seat0) r₂.sum r₀.sum).body 0).sum)]
  have one₄ : fixed g (Fallback.validSignatures (bs.four [0] [] seen)) = .pure 1 := by
    obtain ⟨v₂, e₂⟩ := st.third (by omega)
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    refine counts_one bs rfl rfl hx hx0 (funext fun k => ?_) ⟨y, a, by rw [b]; exact wd⟩ rfl (by rw [h₀₄]; simp)
    simp only [bs, RoundLog.roundingSum, e₂, Option.elim_some, z₂, Pi.zero_apply, Prod.snd_zero, sum_const_zero]
  let M₁ : Fallback.Memory four := { limit := 2, log := [⟨[], true, true, false, 0, 1, 1⟩], short := [(bs.four [0] [] seen, 1)] }
  have b₁ : More.Goes g (More.listed xs A) (Fallback.batch seats4 seat0 key sz4 1 { limit := 2 }) {} ((2 : ℕ), (w, s))
      ((none, true), M₁) m₄ ((n + 11 : ℕ), (w₂, s₄)) := by
    unfold Fallback.batch
    rw [seats4_all]
    refine g₁.bind ?_
    dsimp only
    rw [st.last, if_pos (show t.slots = 0 from rfl), word₀]
    refine g₃.bind ?_
    dsimp only
    refine goes_short (t := t) (b := bs) (k := 1) (ts' := [0]) (Goes.hear xs A _ _ (n + 5) _) rfl
      ⟨by simp, by simp, fun τ u => List.mem_singleton.1 u ▸ img₀ seat0⟩ rfl (by decide) rfl (by rw [held]; exact g₄) one₄ ?_
    have e₁ : Fallback.spent t { limit := 2 } (A (n + 5 + 1)) [] 1 [0].length false 1 = M₁.log := by simp [Fallback.spent, none₀, M₁]
    rw [e₁]
    exact Goes.pure _ _ _
  let lead : Party four := ⟨1, by decide⟩
  have hl : lead ∈ hon t := mem_sdiff.2 ⟨mem_univ _, by decide⟩
  obtain ⟨y₆, a₆, m₆, w₆, g₆, C₆, H₆, q₆⟩ := gather_cappedC (g := g) xs A (n + 11) rfl hl (le_antisymm (min_le hl) (Finset.le_min fun j hj => WithTop.coe_le_coe.2
      (Nat.one_le_iff_ne_zero.2 (mt (four_C j).2 (mem_sdiff.1 hj).2)))) w₂ s₄
    ⟨runAt t T δ r (n + 1) lead, List.mem_of_getElem? ((half₂.runs lead hl).trans (by rw [if_pos hl])), by rw [runAt_dg]; rfl, runAt_seat ..⟩ rfl {} m₄
  have sy₆ (j) : y₆ j = .quiet ∨ y₆ j = .sent {} := (split j).elim (fun c => .inr (by rw [C₆ j c, said]; simp)) (H₆ j)
  obtain ⟨y₇, g₇, f₇⟩ : ∃ y, More.Goes g (More.listed xs A) (coordBeforeCommit t key (t.plan.party t seat0) {} {} 0) m₄ ((n + 12 : ℕ), (w₂, s₄)) (.inl y) m₆
      ((n + 13 : ℕ), (w₆, s₄)) ∧ y.blamed = [] ∧ y.disputes = [] ∧ y.misfit = none ∧ y.silent ≠ [] := by
    obtain ⟨k, e⟩ := member_first t seat0
    rw [e, coordBeforeCommit]
    refine ⟨sortMessages t y₆ ?dd, g₆.bind ?go, List.filter_eq_nil_iff.2 fun j _ => ?names, List.filterMap_eq_nil_iff.2 fun j _ => ?pairs, rfl,
      List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ lead), by rw [q₆]⟩)⟩
    case go =>
      dsimp only
      rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ lead), by rw [q₆]⟩)))))]
      exact Goes.pure _ _ _
    all_goals rcases sy₆ j with e | e <;> simp [e]
  have b₂ : More.Goes g (More.listed xs A) (Fallback.batch seats4 seat0 key sz4 0 M₁) m₄ ((n + 12 : ℕ), (w₂, s₄)) ((some y₇, false), M₁) m₆ ((n + 13 : ℕ), (w₆, s₄)) := by
    unfold Fallback.batch
    rw [seats4_all]
    exact g₇.bind (Goes.pure _ _ _)
  obtain ⟨P, S, l₂⟩ : ∃ P S, More.Goes g (More.listed xs A) (Fallback.lifetime key 4 1 { allowed := seats4 } M₁) m₄ ((n + 11 : ℕ), (w₂, s₄))
      ((P, [(S, y₇)]), M₁) m₆ ((n + 13 : ℕ), (w₆, s₄)) := by
    simp only [Fallback.lifetime]
    refine ⟨Selector.note 0 { allowed := seats4 } seats4 y₇, if y₇.misfit.isSome then seats4 else (Selector.widen 0 { allowed := seats4 } seats4).1,
      (Goes.hear xs A _ _ (n + 10) _).bind ?_⟩
    have again : ({ allowed := seats4 } : Selector four).pick 0 (A (n + 10 + 1)).search = ({ allowed := seats4 }, some (seat0 :: seats4.tail)) := by
      rw [Ablation.Judge.pickPlain four 0 _ _ rfl rfl rfl rfl (by rw [four_on0]; decide), four_on0]
      simp only [List.toFinset_nil, sdiff_empty, Fin.sort_univ]; rfl
    rw [hkey, again]
    simp only [chosen_four]
    exact Goes.bind b₂ ((Goes.pure _ _ _).bind (Goes.pure _ _ _))
  have hU : More.Goes g (More.listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← Fallback.lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {} { limit := 2 })) {}
      ((0 : ℕ), GameState.init) (key, (P, [(S, y₇)]), M₁) m₆ ((n + 13 : ℕ), (w₆, s₄)) := by
    refine (Goes.hear0 xs A {} (path_walk _ hpath rfl).2).bind (Goes.bind ?_ (Goes.pure _ _ _))
    show More.Goes g _ (Fallback.lifetime key 4 (1 + 1) {} _) _ _ _ _ _
    rw [Fallback.lifetime]
    refine (Goes.hear xs A _ _ 0 _).bind ?_
    rw [hkey, pick_four, show seats4 = seat0 :: seats4.tail from rfl]
    simp only [chosen_four]
    exact Goes.bind b₁ (Goes.bind l₂ (Goes.pure _ _ _))
  have hW : Walk g ((Fallback.beside (More.listed xs A) 2 2 ()).serve (host (μR (G := four))) GameState.init)
      (((key, P, [(S, y₇)], m₆.missed), M₁), (w₆, s₄)) := by
    have ha := walk_nest (More.listed xs A) _ _ _ _ _ _ _ hU
    unfold Fallback.beside
    exact Under.map (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) ha
  obtain ⟨j₀, hj₀⟩ := hk.holds.1
  refine ⟨four, More.listed xs A, 2, g, _, _, seats4, _, four_ok, passive_listed (filter_starts xs₀) fun x u => hp.2 x (List.mem_filter.1 u).1,
    ⟨Chain.table_mem, hW, j₀, rp₄ ▸ rp₃ (rp₂ ▸ hk.holds.2.1 j₀ hj₀)⟩, rfl, rfl, (eq_univ_of_forall keeps).trans seats4_all.symm, fun j _ hj => ?_, fun y my => List.mem_singleton.1 my ▸ f₇⟩
  obtain ⟨-, b, hb, b1, b2, b3⟩ := H₄ j (mem_sdiff.2 ⟨mem_univ j, hj⟩)
  exact ⟨b, List.mem_of_getElem? hb, b1, ⟨_, by rw [b2, seats4_all]; exact tk j⟩, b3, _, by rw [b2]; rfl, rfl, rfl⟩
end MoulinHelped.Witness.Beside
