import MoulinMajority.Live.PackedSign.Proof.Keep
import MoulinMajority.Live.Hints.Proof.LinkedMost
/-! # In the middle game each packed batch that commits has a record that stands -/
open Common.Hop MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {g : Oracles} {m : CoordRuns G} {z : St (Mid G g)} {t : Task G} {h : RoundLog G}

theorem rounded_zero (t : Task G) : rounded t 0 0 = 0 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [rounded, residue, both]
theorem both_flat (x : ℕ → Fq) (v : Both Fq) {y : ℕ → Fq} (e : ∀ k < 2816, y k = x k + flat v k) : both y = both x + v := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> have := k.2 <;> simp only [both, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  · rw [e k (by omega), flat, if_pos (by omega)]; exact congrArg _ (dif_pos this)
  · rw [e _ (by omega), flat, if_neg (by omega), Nat.add_sub_cancel_left]; exact congrArg _ (dif_pos this)
theorem public_unpack {w : SessionRecord G} {τ : ℕ} (ne : w.batch.task.rounders.Nonempty) (three : 3 ≤ w.batch.rounds.rounds.length)
    (h3 : Test w.batch.task w.batch.transcript.reply 3) (lt : τ < w.batch.task.attempts) (told : w.batch.revealed τ = some 0) :
    let t := w.batch.task; let r := rounded t (shown t w.batch.rounds τ) 0
    (unpack w).batch.publicNonce τ = both (fun k => w.batch.rounds.roundingSum t (2816 * Correct.roundingPair w.batch.transcript τ + k)) + (modq r.1, modq r.2) := by
  intro t r
  obtain ⟨i, hi⟩ := min_of_nonempty ne
  have sum (n) : (unpack w).batch.rounds.roundingSum t n = w.batch.rounds.roundingSum t n + extra w.batch n := by
    simp only [RoundLog.roundingSum, unpack, List.getElem?_modify_eq, List.getElem?_eq_getElem (show 2 < w.batch.rounds.rounds.length by omega), Option.map_eq_map,
      Option.map_some, Option.elim]
    rw [← sum_erase_add _ _ (mem_of_min hi), ← sum_erase_add _ _ (mem_of_min hi), if_pos hi, add_assoc]
    exact congrArg₂ _ (sum_congr rfl fun j hj => by rw [if_neg fun e => ne_of_mem_erase hj (WithTop.coe_injective (e.symm.trans hi))]) rfl
  have len := lives_length (t := t) (r := w.batch.transcript.reply 3) (by simpa [Test] using h3)
  rw [BatchRecord.publicNonce, unpack_transcript, show (unpack w).batch.revealed τ = some 0 from told, Option.getD_some, rounded_zero]
  refine (add_eq_left.2 (Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero))).trans (both_flat _ _ fun k hk => (sum _).trans (congrArg _ ?_))
  rw [extra, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hk, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, sum_eq_single_of_mem τ (by simp [lt])]
  intro τ' h' n
  obtain ⟨l', e⟩ := mem_filter.1 h'
  have l' : τ' < t.attempts := mem_range.1 l'
  have lt : τ < t.attempts := lt
  simp only [Correct.roundingPair, live_eq] at e
  erw [List.getD_eq_getElem _ _ (len ▸ l'), List.getD_eq_getElem _ _ (len ▸ lt)] at e
  exact absurd ((lives_nodup _ _).getElem_inj_iff.1 e) n
theorem handed_shown (ok : Ok t) (made : Find.Made t h) (n18 : h.rounds.length = 18) {κ} {w : World G} (sane : w.Sane Task.plan)
    (th : ∀ j ∈ t.afterCommit.parties \ G.corrupt, Thru t h κ j w) {τ k : ℕ} (lt : τ < t.attempts) (hk : k < 2816) :
    Correct.handed w (dOn t h []) τ k = shown t h τ k := by
  have F := ok.facts
  have hc : 0 < polysPerUnit t := by have := F.c_pos; omega
  have sl : k % 256 / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul hc).2 (by have := F.c_k.1; rw [mul_comm]; omega)
  have pl : polysPerUnit t * (11 * τ + k / 256) + k % 256 % polysPerUnit t < polysPerVector t := by
    rw [show polysPerVector t = polysPerUnit t * (11 * t.attempts) by unfold polysPerVector; ring]
    exact split_lt (Nat.mod_lt _ hc) (by omega)
  obtain ⟨y, hy⟩ : ∃ y, h.rounds[5]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, -, hp, -⟩ := made 5 y hy
  have rd : RoundLog.read t { h with rounds := h.rounds.take 5 } = h.read t := by
    funext n b j s; simp only [RoundLog.read, List.getElem?_take_of_lt (show 1 < 5 by omega), List.getElem?_take_of_lt (show 2 < 5 by omega)]
  have rid : (dOn t h []).sid.isSome := Transcript.rid_isSome.2 (List.ne_nil_of_length_pos (by simp [dOn, n18]))
  set e := t.slots * (polysPerUnit t * (11 * τ + k / 256) + k % 256 % polysPerUnit t) + k % 256 / polysPerUnit t with he
  have one (j) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : ((w.peerRun (dOn t h []) j).elim 0 (·.own.1.received true j) : Vals) (place t true 6 + e) =
      ((givenAt t true 1 (fun _ => shown t h τ k) e (G.point j)).1, 0) := by
    obtain ⟨c, b, hb, sb, db, -, -, -, rc⟩ := th j hj
    rw [mate_eq sane.toTidy (List.mem_of_getElem? hb) sb (by rw [db]; exact rid) (by rw [db]), Option.elim, rc,
      Find.fold_at ok.packed (fun y : (Party G → Message G) × View G => (y.2.priv j).received) true j (n := 5) (split_lt sl pl) _ (a := y)
        (by rw [List.getElem?_dropLast, if_pos (by omega), hy]), hp]
    have k0 : 0 < t.slots := Nat.pos_of_ne_zero ok.packed
    simp only [if_neg ok.packed, List.length_take, n18, show min 5 18 + 1 = 6 from rfl, RoundLog.gives, rd, shown, hy, Option.elim, if_neg (show 6 ≠ 2 by omega), if_true, ofP]
    rw [show e / t.slots = _ from by rw [he, Nat.mul_add_div k0, Nat.div_eq_of_lt sl, add_zero], show e % t.slots = _ from by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt sl]]
    rfl
  have sub := leastOf_subset t.afterCommit.parties t.f
  have := through_deg (x := G.point) (s := leastOf t.afterCommit.parties t.f)
    ((point_injOn_old ok).mono fun j hj => Task.keepers_subset _ (Task.after_old t ▸ (mem_sdiff.1 (sub hj)).1)) (fun j _ => (ok.setup.1 j).2)
    (leastOf_card (by rw [Task.after_old]; exact honest_keepers ok.setup ok.task)).ge (Tru.deg_fst (givenAt_deg ok true (fun _ => shown t h τ k) e)) 0
  rw [show (0 : ℕ) = slotAt 0 from rfl, if_pos rfl, givenAt_slot ok.setup ok true (Nat.pos_of_ne_zero ok.packed) _ _ one_pos] at this
  refine Eq.trans ?_ (congrArg Prod.fst this)
  simp only [Correct.handed, secretOf, through, Finset.sum_apply, Pi.smul_apply]
  exact congrArg Prod.fst (sum_congr rfl fun j hj => congrArg _ (one j (sub hj)))

theorem stands_of (hG : G.Ok) (hz : Reached z) (un : z.2.2 = false) {w : SessionRecord G} (h : Keeps w m z) (hon : Disjoint w.batch.task.rounders G.corrupt)
    (rep : ∃ j, (j, w.ready.key) ∈ z.2.1.reports) {no I} (hI : w.batch.transcript.sid = some I) (hn : Numbered I no z.1) {τ : ℕ} (live : w.batch.revealed τ ≠ none) :
    Stands g z (unpack w) no τ := by
  obtain ⟨key, i, κ, I', pa, po, op, th, -, b, full, pt, stop, sent⟩ := h
  obtain ⟨⟨S, K, ht⟩, ⟨ok, h0, io⟩, tk, rid, wd, l3, ⟨n18, go, hκ⟩, made⟩ := pa
  have pok : Ok w.batch.task := ⟨hG, ok, h0⟩
  have tz : τ < w.batch.task.attempts ∧ w.batch.revealed τ = some 0 := by
    rw [← tk, hκ] at live ⊢
    simp only [ended, outs] at live ⊢
    rcases e : Packed.coinOf w.batch.task (dOn w.batch.task w.batch.rounds []).reply τ with _ | x <;> rw [e] at live
    · exact absurd rfl live
    · exact ⟨by_contra fun n => (by rw [Packed.coinOf, if_neg n] at e; cases e), rfl⟩
  have rs := (sized pok).sizes
  have pub := public_unpack (w := w) (card_pos.1 (by
    rw [Task.rounders, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]; omega)) (by omega) (go 3 (by omega)) tz.1 tz.2
  have vd := phase_first h0 τ
  obtain ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen⟩ := w
  dsimp only at ht ok h0 io tk rid wd l3 po op th pt stop sent hon rep n18 made pok tz rs pub
  obtain rfl : I' = I := Option.some.inj (rid.symm.trans hI)
  obtain ⟨rfl, pA, pi⟩ := po
  dsimp only at pi
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG (ok.after hG)
  have sane := (midCore hG hz).1
  obtain ⟨late, hl⟩ : ∃ l, l = BatchRecord.late ⟨t, h, load, told⟩ := ⟨_, rfl⟩
  have two : late.length = 2 := by simp [hl, BatchRecord.late, l3]
  obtain ⟨d, hd⟩ : ∃ d, d = dOn t.afterCommit (aft h) ({ request := (ts, msg) } :: late) := ⟨_, rfl⟩
  have wa : first ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen⟩ = d := by rw [hd, hl]; rfl
  rw [wa] at stop sent vd
  obtain ⟨c₀, a, ha, -, da, -, ka, -⟩ := th j₀ hj₀
  obtain ⟨y₃, hy₃⟩ : ∃ y, h.rounds[6]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have four : d.reply 4 = y₃.2.broadcast := by rw [hd, reply_dOn _ (n := 3) (by rw [aft_length n18]; omega), aft_three n18, hy₃]; rfl
  have cand : Correct.roundingPair (BatchRecord.transcript ⟨t, h, load, told⟩) τ = candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) τ :=
    congrArg (candidateOf t · τ) (reply_dOn (t := t) (h := h) [] (n := 2) (by omega))
  have dt : d.task = t.afterCommit := by rw [hd]; rfl
  obtain ⟨K', ht', -⟩ := Task.after_batch ht
  have ready : Correct.Phase.Ready { SessionRecord.phase (unpack ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen⟩) τ with no := no } (z.1, z.2.1) (g (.a p.key.rho)) a := by
    refine ⟨⟨?_, t.signers, K', ?_⟩, rep, ⟨List.mem_of_getElem? ha, by rw [da]; exact Option.isSome_iff_exists.2 ⟨_, rid⟩, by rw [da]; exact hn.trans rid.symm,
      κ, ka, tk⟩, funext fun k => ?_⟩
    · rw [vd, da, dt]; rfl
    · rw [vd, dt]; exact ht'
    have lt := k.2
    have e : (1536 * τ + k) / 1536 = τ ∧ (1536 * τ + k) % 1536 = k := by omega
    simp only [Correct.Phase.image, vd, four, wd y₃ hy₃, dt]
    change (h.word t _ (1536 * τ + k)).2 + Common.image _ (rounded _ ((told τ).getD 0) 0) k = (Mat.app _ (BatchRecord.publicNonce _ τ).1 + (BatchRecord.publicNonce _ τ).2) k
    rw [pub, tz.2, Option.getD_some, rounded_zero]
    have zero (A : Mat) : Common.image A 0 k = 0 := by simp [Common.image, Mat.app, ringMul, modq]
    simp only [zero, add_zero, RoundLog.word, ofQ, e.1, e.2, cand, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply]
    rw [add_add_add_comm, show ∀ v : Vec 6 Fq, nth v k = v k from fun v => dif_pos lt]
    rfl
  refine ⟨a, ready, ?_, fun ds W C hC => ?_⟩
  · rw [pubOf, da]
    refine pub.trans ?_
    have rr : rounded t (shown t h τ) 0 = rounded (dOn t h []).task (fun k => if (dOn t h []).task.slots = 0 then (told τ).getD 0 k else Correct.handed z.1 (dOn t h []) τ k) 0 := by
      refine congrArg (fun x => (0 : Pair) + residue t.row x 0) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2 <;>
        exact ((if_neg h0).trans (handed_shown pok made n18 sane th tz.1 (by omega))).symm
    rw [rr]
    congr 2
    funext k
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ∈ t.afterCommit.parties \ G.corrupt := mem_sdiff.2 ⟨Task.after_old t ▸ rs.2.2.2.2.2.2.2.1 (rs.2.2.2.2.2.2.2.2.1 hj), disjoint_left.1 hon hj⟩
    obtain ⟨c, a', ha', sa, da', -, -, lg, -⟩ := th j hj'
    rw [mate_eq sane.toTidy (List.mem_of_getElem? ha') sa (by rw [da']; exact Option.isSome_iff_exists.2 ⟨_, rid⟩) (by rw [da'])]
    have := congrArg (·[2]?) lg
    simp only [List.getElem?_map] at this
    rcases e1 : h.rounds[2]? with _ | y <;> rcases e2 : a'.log.reverse[2]? with _ | y' <;> rw [e1, e2] at this
    · simp only [e2, Option.elim]
    · cases this
    · cases this
    · simp only [e2, Option.elim, show y'.2 = y.1 j from Option.some.inj this]; rfl
  obtain ⟨D, hD, hC', ct, -, -, un'⟩ := crowd_at hG W h0 n18 (th j₀ hj₀) rid hn
  obtain rfl : _ = C := Option.some.inj (hC'.symm.trans hC)
  rw [vd]
  refine ⟨hd ▸ (un' _).1, by rw [hd, (un' _).2]; simp [two], fun tk' => ?_⟩
  cases full
  · obtain ⟨no', C₀, hn', tr, inv⟩ := stop rfl un
    cases numbered_eq sane hn' hn
    obtain ⟨ds', W', -, hC₁⟩ := inv un
    obtain ⟨D', hD', hC₂, ct', tl', ln', un''⟩ := crowd_at hG W' h0 n18 (th j₀ hj₀) rid hn
    obtain rfl : _ = C₀ := Option.some.inj (hC₂.symm.trans hC₁)
    obtain ⟨u1, u2, u3⟩ := (pins_of W hD).unique hG sane (pins_of W' hD')
    refine absurd ((taken_same (congrArg Transcript.afterCommit u1) u2 u3 _ _).trans (none_taken hG (ok.after hG) ct' io ?_ pA (funext fun τ' => ?_) pt tr)) tk'
    · rw [Crowd.rep, ln', hd]
      simp [Transcript.reply, dOn, List.getD_eq_getElem?_getD, List.getElem?_append_right, two]
    · have w4 : (Up.crowdOf z.1 no D').base.reply 4 = y₃.2.broadcast := by
        rw [← four, hd]; exact (un'' _).1.pre.reply (by have := ln'; rw [Crowd.len, aft_length n18] at this; omega)
      simp only [ReadyBatch.on]
      split_ifs with hτ
      · rw [(pi τ').resolve_left (op τ' hτ), hy₃]
        simp only [images, Crowd.pool, w4, tl', tk, ct', pA, Option.elim]
      · rfl
  obtain ⟨s₀, s₁, s₂, l', f₁, c₂, rfl, fw, fw', -, cases⟩ := path_sign io pt
  rcases cases with ⟨-, e, -⟩ | ⟨s₃, s₄, l'', f₄, rfl, fb, fb', ⟨-, e, -⟩ | ⟨s₅, f₅, rfl, -, fz, fz'⟩⟩
  · cases e
  · cases e
  have one (j) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : ∃ o, Correct.Phase.Sent { SessionRecord.phase (unpack ⟨⟨t, h, load, told⟩, runs, ts, msg, p, [s₀, s₁, s₂, s₃, s₄, s₅]⟩) τ with
      no := no } z.2.1 j o := by
    obtain ⟨c, no', hn', -, a, ha, sa, own, da, hl⟩ := sent rfl j hj
    obtain ⟨wt, lg⟩ := hl _ rfl
    exact ⟨a.own.2, a, List.mem_of_getElem? ha, sa, Prod.ext (own.trans (numbered_eq sane hn' hn)) rfl, wt, by rw [da, vd]; rfl,
      by rw [da, vd]; rfl, _, _, _, _, _, _, lg, rfl, rfl, rfl⟩
  choose! E hE using one
  refine ⟨E, ready, fun j hj => hE j (by rwa [vd, dt] at hj), ?_⟩
  rw [vd, dt]
  simp only [SessionRecord.phase, SessionRecord.round, unpack, List.getD_cons_succ, List.getD_cons_zero, fw', fb', fz', Option.getD_some]
  exact ⟨fw, fb, fz⟩
end MoulinMajority.Live.PackedSign
