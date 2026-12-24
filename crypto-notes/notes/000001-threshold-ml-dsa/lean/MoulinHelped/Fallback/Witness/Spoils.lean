import MoulinHelped.Fallback.Witness.Turns
/-! The run in which missed attempts reach the limit, and six rounds end with a finding. -/
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.CoordinatorWitness MoulinHelped.Fast.Witness
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)

theorem too_long {G : Setup} (b : Fallback.BatchSeen G) {t : Task G} (ht : b.task = t) (h0 : t.slots = 0) {m : Party G → Vals} {u u' u''} {h₄ : Vals}
    (h : ∀ τ < 2, ((∑ j ∈ t.signers, m j + h₄) (1280 * τ + 512)).1 = ((600000 - (b.publicNonce τ).1 ⟨512, by decide⟩).val : Moulin.Fp)) :
    fixed Chain.table (Fallback.validSignatures (b.four [0, 1] [] [u, u', u'', (m, {}, h₄)])) = .pure 0 := by
  subst ht
  rw [Fallback.valid_count, taken_all b _ (by decide), List.countP_eq_zero.2 fun τ hτ => ?_]
  have lt : τ < 2 := by simp at hτ; omega
  rw [decide_eq_true_eq]
  rintro ⟨-, p, -, wt, -, acc⟩
  rw [Correct.Accepted, Correct.accepts_eq] at acc
  have short := (of_eq_true (pure_inj acc)).1.1
  have big := Correct.abs_le_size (centred ((b.four [0, 1] [] [u, u', u'', (m, {}, h₄)] τ).z
    (Correct.picksAt Chain.table (b.four [0, 1] [] [u, u', u'', (m, {}, h₄)] 0)) p)) ⟨512, by decide⟩
  have z : (b.four [0, 1] [] [u, u', u'', (m, {}, h₄)] τ).z (Correct.picksAt Chain.table (b.four [0, 1] [] [u, u', u'', (m, {}, h₄)] 0)) p ⟨512, by decide⟩ =
      ((600000 : ℕ) : Fq) := by
    rw [Correct.Phase.z, taken_all b _ (by decide)]
    have i : [0, 1].idxOf τ = τ := by interval_cases τ <;> rfl
    have a : b.transcript.afterCommit.task = b.task := congrArg Transcript.task (Transcript.after_plain h0)
    show ((((∑ j ∈ b.transcript.afterCommit.task.signers, m j + h₄) (1280 * [0, 1].idxOf τ + 512)).1.val : ℕ) : Fq) + 0 + (b.publicNonce τ).1 _ = _
    rw [a, i, h τ lt, ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans (by decide)), ZMod.natCast_zmod_val]
    simp
  simp only [centred] at big
  rw [z, ZMod.valMinAbs_natCast_of_le_half (by decide)] at big
  simp only [Correct.assemble] at short
  have : (600000 : ℤ) ≤ _ := le_trans (by norm_num) big
  omega
set_option maxHeartbeats 800000 in
theorem limitGivesSix : Fallback.Witness.LimitGivesSix := by
  set g : Oracles := Chain.table
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task four, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact four_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨seat0, show seat0 ∈ four.members 0 from four_on0 ▸ mem_univ _⟩, by show 4 ≤ #(four.members 0); rw [four_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := key_table four_ok t₀ hok₀ (by rw [ht₀]; rfl) δ (by rw [ht₀]; rfl)
  obtain ⟨xs₀, n₀, key, w, s, hp, hk⟩ := Wit.keyN_at four_ok t₀ ht₀ hok₀ (card_pos.1 (by rw [four_hon hall₀]; norm_num))
    (by rw [four_hon hall₀]; decide) (by decide) hδ hT₀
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
  obtain ⟨T, r, N, κ, hF, live, hline⟩ := follows_all four_ok g hok rfl rfl ne hδ (More.slot t w.runs.length)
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
  let ts : List ℕ := [0, 1]
  let no (j) := (entryAt t T δ r w.committed n j κ).runNo
  let R (j) := lrun g t (hon t) own no D₀ (fun j => batchQ t key D₀ κ.revealed j) 2 j
  let r₀ : Broadcast four := { sum := 0 }
  let ch (j) := chOf (pickAt g t.row (p j).A (muOf g (p j) []) (tildes (p j) ts r₀.sum))
  let lv (j) := ts.filter (ch j · ≠ none)
  let f₁ (j) := sentW (G := four) (p j).A ts ((p j).on ts)
  let f₂ (j) := sentGv t (p j).maskedKey (ch j) ts (lv j) r₀.sum
  let f₃ (j) := sentAcc t j (ch j) (lv j) r₀.sum
  let f₄ (j) := sentShut t j (ch j) (lv j) r₀.sum r₀.sum
  let h₀ : ℕ → Vals | 0 => ((f₁ seat0).body 0).sum | 1 => ((f₂ seat0).body 0).sum | 2 => ((f₃ seat0).body 0).sum | _ => ((f₄ seat0).body 0).sum
  let x₁ (j) := -formed (shortRun (R j) ts []).transcript j (R j).own.2 (f₁ j) 0
  let x₂ (j) := -formed (heardRun (shortRun (R j) ts []) r₀).transcript j (R j).own.2 (f₂ j) 0
  let x₃ (j) := -formed (heardRun (heardRun (shortRun (R j) ts []) r₀) r₀).transcript j (R j).own.2 (f₃ j) 0
  let x₄ (j) := -formed (heardRun (heardRun (heardRun (shortRun (R j) ts []) r₀) r₀) r₀).transcript j (R j).own.2 (f₄ j) 0
  let y₀ := (sentAfter t T δ r 2, V t T δ r 2)
  let pub := Fallback.BatchSeen.publicNonce ⟨t, key, { rounds := [y₀, y₀, y₀] }, [], κ.revealed⟩
  let Z : Vals := fun k => (((600000 - (pub (k / 1280)).1 ⟨512, by decide⟩).val : Moulin.Fp), 0)
  let sent (y : Vals) (j : Party four) : Vals := if j ∈ four.corrupt then y else 0
  let A : ℕ → CorruptReply four := fun e => { saying key (if e < n + 3 then fun j => .sent (sentAfter t T δ r (e - 2) j)
    else if e = n + 3 then fun j => .sent ((F j).body (own j)) else if e = n + 4 then fun j => .sent ((F' j).body (own j))
    else if e = n + 7 then fun _ => .sent { sum := -h₀ 0 } else if e = n + 8 then fun _ => .sent { sum := -h₀ 1 } else if e = n + 9 then fun _ => .sent { sum := -h₀ 2 }
      else if e = n + 10 then fun _ => .sent { sum := Z - h₀ 3 } else if e = n + 12 then fun _ => .disclosed 0 0 else fun _ => .quiet) with
    request := if e = n + 6 then some ([0, 1, 2], []) else some ([2], [])
    plus := if e = n + 6 then x₁ else if e = n + 7 then x₂ else if e = n + 8 then x₃ else x₄ }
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
  obtain ⟨y₂, a₂, m₂, w₂, s₂, g₂, C₂, H₂, half₂, rp₂, mt₂, sd₂, lh₂⟩ := gather_enterF own xs A (n + 2) rfl rfl hδ hc' (n := n) (by omega) Fo.calm Fo.done half₁ s
    st.view m₁ fun j hj => by rw [ps₁]; exact if_pos hj
  have split (j) : j ∈ four.corrupt ∨ j ∈ hon t := (mem_union.1 (hon_union t (mem_univ j))).symm
  have said (e) : (A e).said = if e < n + 3 then fun j => .sent (sentAfter t T δ r (e - 2) j) else if e = n + 3 then fun j => .sent ((F j).body (own j))
      else if e = n + 4 then fun j => .sent ((F' j).body (own j)) 
      else if e = n + 7 then fun _ => .sent { sum := -h₀ 0 } else if e = n + 8 then fun _ => .sent { sum := -h₀ 1 } else if e = n + 9 then fun _ => .sent { sum := -h₀ 2 }
      else if e = n + 10 then fun _ => .sent { sum := Z - h₀ 3 } else if e = n + 12 then fun _ => .disclosed 0 0 else fun _ => .quiet := rfl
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
  have pad (e j) : Fallback.sharedPad t (A e) j = (A e).plus j := if_neg (not_disjoint_iff.2 ⟨seat0, keeps _, (four_C _).2 rfl⟩)
  have sums (y y' : Vals) : ∑ j ∈ t.signers, (if j ∈ four.corrupt then y else y') = y + (y' + y' + y') := by
    rw [eq_univ_of_forall keeps, show (univ : Finset (Party four)) = insert seat0 (univ \ four.corrupt) by decide, sum_insert (by decide),
      sum_congr rfl (g := fun _ => y') fun j hj => if_neg (mem_sdiff.1 hj).2, if_pos ((four_C seat0).2 rfl), sum_const,
      show #(univ \ four.corrupt) = 3 by decide, three_nsmul, add_assoc]
  rw [← Fallback.same_late] at g₃
  obtain ⟨o₃, g₃, e₃⟩ := goes_unmap g₃
  obtain ⟨l₃, rfl⟩ : ∃ l, o₃ = .inr (some (p seat0), c₃, l) := by rcases o₃ with _ | ⟨_, _, l⟩ <;> cases e₃; exact ⟨l, rfl⟩
  let bs : Fallback.BatchSeen four := ⟨t, key, h₁, l₃, κ.revealed⟩
  have none₀ : t.parties \ t.signers = ∅ := by rw [eq_univ_of_forall keeps]; exact sdiff_self
  have held : bs.held = 0 := funext fun x => by
    show (if x = .part then ∑ j ∈ t.parties \ t.signers, _ else 0) = _
    rw [none₀, sum_empty, ite_self]; rfl
  have back0 (d j o f) : formed (G := four) d j o f (-formed d j o f 0) = 0 := by simp [formed]
  have true₀ (y : Vals) : r₀ = { sum := ∑ j ∈ t.signers, sent (-y) j + y } := by simp only [sent, sums, add_zero, neg_add_cancel]; rfl
  obtain ⟨m₄, s₄, g₄, rp₄, mt₄, -, H₄⟩ := short_phase (g := g) t xs A (n + 6) seat0 univ 0 (fun j _ => keeps j) (fun _ => rfl) (fun _ _ => rfl)
    (same.symm ▸ inj₃) (R := R) (p := p) (ts := ts) [] (Fallback.sharedPad t (A (n + 6))) w₂ s₃ (fun d => by simp only [padsAt, side₃]; rfl) (by rw [spent₃]; decide)
    (by decide) ⟨0, by decide⟩ (fun j _ τ u => (v j).2.2.2.2.2.2.2.2.2 τ (live τ (by simp [ts] at u; omega)))
    (fun j hj => ⟨by rw [same] at hj; exact hc₃ j hj ▸ lh₃.runs j hj, (seat j).1, tk j, by simp only [R, lrun, (v j).2.2.2.2.2.2.2.2.1]; rfl⟩) m₃
    (sent (-h₀ 0)) (sent (-h₀ 1)) (sent (-h₀ 2)) (sent (Z - h₀ 3)) r₀ r₀ r₀ (fun j a b => (a (by rw [same]; exact mem_sdiff.2 ⟨mem_univ j, b⟩)).elim) (true₀ _) (true₀ _) (true₀ _)
    (fun j c => ⟨by rw [said]; simp [sent, c], by rw [said]; simp [sent, c], by rw [said]; simp [sent, c], by rw [said, if_neg (by omega)]; simp [sent, c]⟩) fun j hj => by
      have p₁ : (A (n + 6)).plus j = x₁ j := by simp [A]
      have p₂ : (A (n + 6 + 1)).plus j = x₂ j := by simp [A]
      have p₃ : (A (n + 6 + 2)).plus j = x₃ j := by simp [A]
      have p₄ : (A (n + 6 + 3)).plus j = x₄ j := by simp [A]
      have nil (y) : sent y j = 0 := if_neg (mem_sdiff.1 hj).2
      simp only [pad, p₁, p₂, p₃, p₄, nil]
      refine ⟨?_, ?_, ?_, ?_, fun k _ => ?_⟩
      iterate 4 erw [back0]; exact (shown_zero ..).symm
      erw [back0]; exact add_zero _
  rw [same] at H₄
  let p' (j) : ReadyBatch := { p j with image := fun τ => if τ ∈ ts then none else (p j).image τ }
  have img₅ (j) : (p' j).image 2 ≠ none := by simpa [p', ts] using (v j).2.2.2.2.2.2.2.2.2 2 (live 2 (by decide))
  obtain ⟨y₅, a₅, m₅, s₅, g₅, C₅, H₅, rp₅, same₅, opened⟩ := gather_openF (g := g) t (Dl g t (hon t) own D₀ (fun j => batchQ t key D₀ κ.revealed j) 2) xs A (n + 11) rfl rfl
    (p := p') (c := c₃) inj₃ 2 [] w₂ s₄ ((Nat.add_le_add_right mt₄ _).trans (by rw [spent₃]; decide)) (fun j _ => img₅ j)
    (fun j hj => ⟨_, (H₄ j hj).1, (seat j).1, (seat j).2.2, rfl⟩) {} m₄
  have w0 (j) (c : j ∈ four.corrupt) : y₅ j = .disclosed 0 0 := by rw [C₅ j c, said]; simp
  have lst : t.sortedParties = seats4 := Fin.sort_univ _
  have nm (due : Response four → Prop) (a : ∀ b, due (.sent b)) (b : ¬ due (.disclosed 0 0)) : (sortMessages t y₅ due univ).blamed = [seat0] := by
    rw [show [seat0] = seats4.filter fun j => decide (j.val = 0) by decide, sortMessages, lst]
    refine List.filter_congr fun j _ => ?_
    rcases split j with c | c
    · simp [w0 j c, b, (four_C j).1 c]
    · obtain ⟨b', e⟩ := H₅ j c; simp [e, a, mt (four_C j).2 (mem_sdiff.1 c).2]
  obtain ⟨_, m₆, _, g₆, x, rfl, rfl, xn, xp, xs', xm⟩ : Can g (More.listed xs A) (coordAfterCommit t seat0 univ (signing t seat0 (p' seat0) [2] []) {}
      (fun j => move (.online (.sign (c₃ j) [2] []))) true true c₃ none) m₄ ((n + 12 : ℕ), (w₂, s₄)) fun y σ => ∃ x, y = .inl x ∧ σ = ((n + 13 : ℕ), (w₂, s₅)) ∧
        x.blamed = [seat0] ∧ x.disputes = [] ∧ x.silent = [] ∧ x.misfit = none := by
    refine late_served t seat0 _ ?_
    obtain ⟨k₀, hq, hk₀⟩ := signing_start t seat0 (p' seat0) [2] []
    obtain ⟨f₀, k₁, e₀, -⟩ := hk₀ (muAt g (p' seat0) [])
    obtain ⟨k₂, e, -⟩ := map_fly (φ := fun _ : Unit => (none : Option ReadyBatch)) (p := (servedW g (signing t seat0 (p' seat0) [2] [])).2)
      ((congrArg Prod.snd (served_map _ _)).symm.trans (by rw [hq, servedW]; erw [e₀]; rfl))
    rw [e, coordAfterCommit]
    refine ⟨.inl (sortMessages t y₅ ?dd univ), m₅, _, g₅.bind ?gg, _, rfl, rfl, nm _ ?n1 ?n2, List.filterMap_eq_nil_iff.2 fun j _ => ?n3,
      List.filter_eq_nil_iff.2 fun j _ => ?n4, rfl⟩
    case gg =>
      dsimp only
      rw [if_pos (.inl (by rw [nm _ (fun _ => rfl) (by simp)]; simp))]
      exact Goes.pure _ _ _
    case n1 => exact fun _ => rfl
    case n2 => simp
    all_goals rcases split j with c | c; simp [w0 j c]; obtain ⟨b', e⟩ := H₅ j c; simp [e]
  obtain ⟨names, pairs, silent, misfit⟩ := x
  cases xn; cases xp; cases xs'; cases xm
  rw [← Fallback.same_late] at g₆
  obtain ⟨o₆, g₆, e₆⟩ := goes_unmap g₆
  obtain rfl : o₆ = .inl { blamed := [seat0] } := by rcases o₆ with _ | _ <;> cases e₆; rfl
  let seen := [(sent (-h₀ 0), r₀, h₀ 0), (sent (-h₀ 1), r₀, h₀ 1), (sent (-h₀ 2), r₀, h₀ 2), (sent (Z - h₀ 3), ({} : Broadcast four), h₀ 3)]
  have none₄ : fixed g (Fallback.validSignatures (bs.four ts [] seen)) = .pure 0 := by
    obtain ⟨v₂, e₂⟩ := st.third (by omega)
    obtain ⟨y, a, b⟩ := fl 2 (by omega)
    cases e₂.symm.trans a
    refine too_long bs rfl rfl (fun τ u => ?_)
    have e : bs.publicNonce τ = pub τ := by
      simp only [pub, bs, y₀, Fallback.BatchSeen.publicNonce, RoundLog.roundingSum, e₂, show t.slots = 0 from rfl, if_true, Option.elim_some,
        show v₂.broadcast = _ from b, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [e, show ∑ j ∈ t.signers, sent (Z - h₀ 3) j = _ from sums _ _, add_zero, add_zero, add_zero, sub_add_cancel]
    simp only [Z]
    rw [show (1280 * τ + 512) / 1280 = τ by omega]
  let kept := [(bs.four ts [] seen, 0)]
  let M₁ : Fallback.Log := [⟨[], true, true, false, 0, 2, 0⟩]
  let M : Fallback.Memory four := { limit := 2, log := ⟨[], false, true, true, 0, 1, 0⟩ :: M₁, short := kept }
  have b₁ : More.Goes g (More.listed xs A) (Fallback.batch seats4 seat0 key sz4 2 { limit := 2 }) {} ((2 : ℕ), (w, s))
      ((some { blamed := [seat0] }, false), M) m₆ ((n + 13 : ℕ), (w₂, s₅)) := by
    unfold Fallback.batch
    rw [seats4_all]
    refine g₁.bind ?_
    dsimp only
    rw [st.last, if_pos (show t.slots = 0 from rfl), word₀]
    refine g₃.bind ?_
    dsimp only
    refine goes_short (t := t) (b := bs) (k := 2) (ts' := ts) (l := seen) (Goes.hear xs A _ _ (n + 5) _) (if_pos rfl)
      ⟨by simp, by decide, fun τ u => (v seat0).2.2.2.2.2.2.2.2.2 τ (live τ (by simp at u; omega))⟩ rfl (by decide) rfl (by rw [held]; exact g₄) none₄ ?_
    have e₁ : Fallback.spent t { limit := 2 } (A (n + 5 + 1)) [] 2 ts.length false 0 = M₁ := by simp [Fallback.spent, none₀, M₁, ts]
    have e₂ : Fallback.spent t { limit := 2, log := M₁, short := kept } (A (n + 10 + 1)) [] 0 1 true 0 = M.log := by simp [Fallback.spent, none₀, M]
    rw [e₁]
    have fin := goes_fails (t := t) (b := bs) (n := 0) (M := { limit := 2, log := M₁, short := kept }) (signed := false) (Goes.hear xs A _ _ (n + 10) _)
      (if_neg (by omega)) ⟨by simp, by simp, fun τ u => List.mem_singleton.1 u ▸ img₅ seat0⟩
      (by simp [Fallback.kind, Fallback.allows, Fallback.count, Fallback.since, M₁, none₀]) g₆
    rw [show ([2] : List ℕ).length = 1 from rfl, e₂] at fin
    rw [show decide (false = true ∨ 0 < 0) = false from rfl]
    exact fin
  let P : Selector four := Selector.note 0 { allowed := seats4 } seats4 { blamed := [seat0] }
  have eP : P = { allowed := seats4, blamed := [seat0], failed := true } := by simp [P, Selector.note]
  have l₂ : More.Goes g (More.listed xs A) (Fallback.lifetime key 4 2 P M) m₆ ((n + 13 : ℕ), (w₂, s₅)) ((P, []), M) m₆ ((n + 14 : ℕ), (w₂, s₅)) := by
    rw [Fallback.lifetime]
    refine (Goes.hear xs A _ _ (n + 12) _).bind ?_
    have := Ablation.Judge.pickNone four 0 P (A (n + 12 + 1)).search (by rw [eP]) (by rw [eP]) (by rw [eP]) (by rw [eP, four_on0]; decide)
    rw [hkey]
    split
    · rename_i e; rw [e] at this; cases this
    · exact Goes.pure _ _ _
  have hU : More.Goes g (More.listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← Fallback.lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 3 {} { limit := 2 })) {}
      ((0 : ℕ), GameState.init) (key, (P, [(seats4, { blamed := [seat0] })]), M) m₆ ((n + 14 : ℕ), (w₂, s₅)) := by
    refine (Goes.hear0 xs A {} (path_walk _ hpath rfl).2).bind (Goes.bind ?_ (Goes.pure _ _ _))
    show More.Goes g _ (Fallback.lifetime key 4 (2 + 1) {} _) _ _ _ _ _
    rw [Fallback.lifetime]
    refine (Goes.hear xs A _ _ 0 _).bind ?_
    rw [hkey, pick_four, show seats4 = seat0 :: seats4.tail from rfl]
    simp only [chosen_four]
    exact Goes.bind b₁ (Goes.bind l₂ (Goes.pure _ _ _))
  have hW : Walk g ((Fallback.beside (More.listed xs A) 3 2 ()).serve (host (μR (G := four))) GameState.init)
      (((key, P, [(seats4, { blamed := [seat0] })], m₆.missed), M), (w₂, s₅)) := by
    have ha := walk_nest (More.listed xs A) _ _ _ _ _ _ _ hU
    unfold Fallback.beside
    exact Under.map (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) ha
  obtain ⟨j₀, hj₀⟩ := hk.holds.1
  refine ⟨four, More.listed xs A, 3, g, _, _, seats4, seat0, four_ok, passive_listed (filter_starts xs₀) fun x u => hp.2 x (List.mem_filter.1 u).1,
    ⟨Chain.table_mem, hW, j₀, rp₅ ▸ rp₄ ▸ rp₃ (rp₂ ▸ hk.holds.2.1 j₀ hj₀)⟩, List.mem_finRange _, (four_C _).2 rfl, rfl, congrArg (·.blamed) eP, rfl,
    fun j _ hj => ?_, fun j _ hj => ?_⟩
  · have hj' : j ∈ hon t := mem_sdiff.2 ⟨mem_univ j, hj⟩
    obtain ⟨-, b, hb, b1, b2, b3⟩ := H₄ j hj'
    refine ⟨b, List.mem_of_getElem? ((same₅ _ (fun l hl => ?_) (List.getElem?_eq_some_iff.1 hb).1).trans hb), b1,
      ⟨_, by rw [b2, seats4_all]; exact tk j⟩, b3, _, by rw [b2]; rfl, rfl, rfl⟩
    have := (List.getElem?_eq_some_iff.1 (lh₃.runs l hl)).1
    rw [hc₃ l hl]; exact (this.trans_le (Nat.le_add_right ..)).ne'
  · obtain ⟨a, ma, a1, a2, a3⟩ := opened j (mem_sdiff.2 ⟨mem_univ j, hj⟩)
    exact ⟨a, ma, a1, ⟨_, by rw [a2, seats4_all]; rfl⟩, a3, _, by rw [a2]; rfl, rfl, rfl⟩
end MoulinHelped.Witness.Beside
