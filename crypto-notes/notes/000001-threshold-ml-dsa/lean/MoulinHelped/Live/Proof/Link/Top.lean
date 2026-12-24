import MoulinHelped.Live.Proof.Link.Count
import MoulinHelped.Live.Proof.Link.Lifetime
import MoulinHelped.Live.Proof.Reported
import MoulinHelped.Live.Proof.ShortPhase
/-! # Liveness of helped Moulin: the coordinator's records in the middle game -/
open MoulinMajority
open Common MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {g : Oracles} {m : CoordRuns G} {z : St (Mid G g)}

theorem taken_same {C C' : Crowd G} (h1 : C.base = C'.base) (h2 : C.told = C'.told) (h3 : C.tot = C'.tot) (d key) :
    C.taken g d key = C'.taken g d key := by
  have t : C.t = C'.t := congrArg Transcript.task h1
  have rep : C.rep d 3 = C'.rep d 3 := by unfold Crowd.rep Crowd.len; rw [h1]
  have pool : C.pool g key = C'.pool g key := by unfold Crowd.pool Crowd.diff; rw [t, h1, h2, h3]
  have ts : C.ts d = C'.ts d := by unfold Crowd.ts; rw [rep]
  have c : C.c g d key = C'.c g d key := by unfold Crowd.c Crowd.pick Crowd.mu Crowd.msg Crowd.w; rw [rep, pool, ts, t, h3]
  have live : C.live g d key = C'.live g d key := by unfold Crowd.live; rw [c, ts]
  have acc : C.acc g d key = C'.acc g d key := by unfold Crowd.acc Crowd.gv; rw [live, c, pool, t, h3]
  unfold Crowd.taken; rw [live, acc]
theorem reply_dOn {t : Task G} {h : RoundLog G} (l : List (Broadcast G)) {n : ℕ} (hn : n < h.rounds.length) :
    (dOn t h l).reply (n + 1) = h.rounds[n]?.elim {} (·.2.broadcast) := by
  simp [Transcript.reply, dOn, List.getD_eq_getElem?_getD, List.getElem?_append_left, hn]
theorem none_taken (hG : G.Ok) {t : Task G} (ok : t.Ok) (hn : t.receivers = ∅) {C : Crowd G} (ct : C.t = t) {d p ts msg i l b} (io : i ∈ t.parties)
    (rep : C.rep d 3 = { request := (ts, msg) }) (pA : p.A = g (.a p.key.rho)) (on : p.on ts = (C.pool g p.key).on ts)
    (pt : Path g t i (signing t i p ts msg) l b false) (tr : TrueIn g t C p.key d l.dropLast) : C.taken g d p.key = [] := by
  obtain ⟨s₀, s₁, s₂, l', f₁, c₂, rfl, -, -, fc, cases⟩ := path_sign io pt
  have e1 : C.ts d = ts := by rw [Crowd.ts, rep]
  have e2 : C.msg d = msg := by rw [Crowd.msg, rep]
  have ne : l' ≠ [] := by rcases cases with ⟨-, -, e⟩ | ⟨_, _, _, _, rfl, -⟩; exacts [List.ne_nil_of_length_eq_add_one e, nofun]
  have w : (MoulinHelped.restOf t (0, 1536 * ts.length) c₂).1 = C.w g d p.key := by
    have := fit_rest hG ok hn fc Lin.zero (E := 0) _ _ (tr.1 s₂ (by simp [List.dropLast_cons_of_ne_nil, ne]))
    rw [e1] at this
    rw [this, Crowd.w, e1, cut_cut_self]
  have live : liveOn g t p ts msg (MoulinHelped.restOf t (0, 1536 * ts.length) c₂).1 = C.live g d p.key := by
    unfold liveOn Crowd.live Crowd.c Crowd.pick Crowd.mu
    rw [w, e1, e2, ct, pA, show tildes p ts = tildes (C.pool g p.key) ts by funext w τ; simp only [tildes, on]]
  rw [live] at cases
  rcases cases with ⟨e, -⟩ | ⟨s₃, s₄, l'', f₄, rfl, f4, -, ⟨e, -, len⟩ | ⟨_, _, -, e, -⟩⟩
  · rw [Crowd.taken, e]; rfl
  · obtain ⟨E, hE, h⟩ := tr.2 s₄ (by simp [List.dropLast_cons_of_ne_nil, List.ne_nil_of_length_eq_add_one len])
    have totc (τ) := hE (.noise τ) nofun nofun
    have : f₄ 0 = C.acc g d p.key := by
      rw [fit_total hG ok hn f4 (lin_accPoints t _ _) h, Crowd.acc, ct]
      simp only [accPoints, totc]
    rw [Crowd.taken, ← this]; exact e
  · cases e
theorem stands_of (hG : G.Ok) (hz : Reached z) (un : z.2.2 = false) {w : SessionRecord G} (h : Keeps' w m z) (hon : Disjoint w.batch.task.rounders G.corrupt)
    (short : w.fast → Disjoint w.batch.task.parties G.corrupt ∧ w.TrueSums) (rep : ∃ j, (j, w.ready.key) ∈ z.2.1.reports) {no I} (hI : w.batch.transcript.sid = some I) (hn : Numbered I no z.1) {τ : ℕ} :
    Stands g z w no τ := by
  obtain ⟨key, i, κ, I', pa, po, op, th, -, dp, six, four'⟩ := h
  obtain ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen, fast⟩ := w
  obtain ⟨⟨S, K, ht⟩, ⟨ok, h0, io⟩, tk, rid, wd, l3⟩ := pa
  dsimp only at ht ok h0 io tk rid wd l3 po op th six four' hon short rep
  obtain rfl : I' = I := Option.some.inj (rid.symm.trans hI)
  obtain ⟨rfl, pA, pi⟩ := po
  dsimp only at pi
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  have sane := (midCore hG hz).1
  obtain ⟨late, hl⟩ : ∃ l, l = BatchRecord.late ⟨t, h, load, told⟩ := ⟨_, rfl⟩
  have two : late.length = 2 := by simp [hl, BatchRecord.late, l3]
  obtain ⟨d, hd⟩ : ∃ d, d = dOn t h ({ request := (ts, msg), fast := fast } :: late) := ⟨_, rfl⟩
  have wa : SessionRecord.«at» ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen, fast⟩ = d := by rw [hd, hl]; rfl
  have aft : (BatchRecord.transcript ⟨t, h, load, told⟩).afterCommit = dOn t h [] := Transcript.after_plain h0
  have vd : (SessionRecord.phase ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen, fast⟩ τ).d = d := by
    cases fast <;> simp only [SessionRecord.phase, SessionRecord.short, Correct.FastPhase.phase, BatchRecord.ready, aft, hd, hl] <;> rfl
  have vk : let v := SessionRecord.phase ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen, fast⟩ τ
      v.key = p.key ∧ v.τ = τ ∧ v.told = told ∧ v.pub = BatchRecord.publicNonce ⟨t, h, load, told⟩ τ := by cases fast <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨ds₀, W₀, -⟩ := invM hG logged_carriedM hz un
  obtain ⟨D₀, -, hC₀, ct₀, -, ln₀, -⟩ := crowd_at hG W₀ h0 (th j₀ hj₀) rid hn
  have five : 5 ≤ h.rounds.length := by
    have := (W₀.tidy.crowds.2 no _ hC₀).2.2.2.1 (by rw [ct₀, ht]; rfl)
    rw [← ln₀, Crowd.len]; omega
  obtain ⟨c₀, a, ha, -, da, -, ka, -⟩ := th j₀ hj₀
  obtain ⟨y₃, hy₃⟩ : ∃ y, h.rounds[3]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have four : d.reply 4 = y₃.2.broadcast := by rw [hd, reply_dOn _ (n := 3) (by omega), hy₃]; rfl
  have cand : Correct.roundingPair (BatchRecord.transcript ⟨t, h, load, told⟩) τ = candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) τ :=
    congrArg (candidateOf t · τ) (reply_dOn (t := t) (h := h) [] (n := 2) (by omega))
  have dt : d.task = t := by rw [hd]; rfl
  have ready : Correct.Phase.Ready { SessionRecord.phase ⟨⟨t, h, load, told⟩, runs, ts, msg, p, seen, fast⟩ τ with no := no } (z.1, z.2.1) (g (.a p.key.rho)) a := by
    refine ⟨⟨?_, S, K, ?_⟩, vk.1 ▸ rep, ⟨List.mem_of_getElem? ha, by rw [da]; exact Option.isSome_iff_exists.2 ⟨_, rid⟩, by rw [da]; exact hn.trans rid.symm,
      κ, ka, tk.trans vk.2.2.1.symm⟩, funext fun k => ?_⟩
    · rw [vd, da, dt]; exact (Task.after_plain h0).symm
    · rw [vd, dt, vk.1]; exact ht
    have lt := k.2
    have e : (1536 * τ + k) / 1536 = τ ∧ (1536 * τ + k) % 1536 = k := by omega
    simp only [Correct.Phase.image, vd, vk.2.1, four, wd y₃ hy₃, dt]
    simp only [ofQ, e.1, e.2, vk.2.1, vk.2.2.1, vk.2.2.2, BatchRecord.publicNonce, cand, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply, Common.image, imageOf]
    rw [add_add_add_comm, show ∀ v : Vec 6 Fq, nth v k = v k from fun v => dif_pos lt]
    rfl
  refine ⟨a, vk.1 ▸ ready, ?_, fun ds W C hC => ?_⟩
  · rw [pubOf, da]
    simp only [vk.2.2.1, vk.2.2.2, BatchRecord.publicNonce, if_pos h0]
    congr 2
    funext k
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨t.holders_subset ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))), disjoint_left.1 hon hj⟩
    obtain ⟨c, a', ha', sa, da', -, -, lg⟩ := th j hj'
    rw [mate_eq sane.toTidy (List.mem_of_getElem? ha') sa (by rw [da']; exact Option.isSome_iff_exists.2 ⟨_, rid⟩) (by rw [da'])]
    have := congrArg (·[2]?) lg
    simp only [List.getElem?_map] at this
    rcases e1 : h.rounds[2]? with _ | y <;> rcases e2 : a'.log.reverse[2]? with _ | y' <;> rw [e1, e2] at this
    · simp only [e2, Option.elim]
    · cases this
    · cases this
    · simp only [e2, Option.elim, show y'.2 = y.1 j from Option.some.inj this]; rfl
  obtain ⟨D, hD, hC', ct, -, -, un'⟩ := crowd_at hG W h0 (th j₀ hj₀) rid hn
  obtain rfl : _ = C := Option.some.inj (hC'.symm.trans hC)
  rw [vd, vk.1]
  refine ⟨hd ▸ (un' _).1, by rw [hd, (un' _).2]; simp [two], fun tk' => ?_⟩
  have same {ds'} (W' : Well z.1 g z.2.1 ds') {D'} (hD' : ds'[no]? = some D') : (Up.crowdOf z.1 no D').taken g d p.key ≠ [] := by
    obtain ⟨u1, u2, u3⟩ := (pins_of W hD).unique hG sane (pins_of W' hD')
    rwa [← taken_same (C := Up.crowdOf z.1 no D) (C' := Up.crowdOf z.1 no D') (congrArg Transcript.afterCommit u1) u2 u3]
  have on {D'} (ct' : (Up.crowdOf z.1 no D').t = t) (tl' : (Up.crowdOf z.1 no D').told = κ.revealed) (ln' : (Up.crowdOf z.1 no D').len = h.rounds.length)
      (un'' : (Up.crowdOf z.1 no D').Under d) : (Up.crowdOf z.1 no D').rep d 3 = { request := (ts, msg), fast := fast } ∧ p.on ts = ((Up.crowdOf z.1 no D').pool g p.key).on ts := by
    refine ⟨?_, funext fun τ' => ?_⟩
    · rw [Crowd.rep, ln', hd]
      simp [Transcript.reply, dOn, List.getD_eq_getElem?_getD, List.getElem?_append_right, two]
    have w4 : (Up.crowdOf z.1 no D').base.reply 4 = y₃.2.broadcast := by
      rw [← four]; exact un''.pre.reply (by have := ln'; rw [Crowd.len] at this; omega)
    simp only [ReadyBatch.on]
    split_ifs with hτ
    · rw [(pi τ').resolve_left (op τ' hτ), hy₃]
      simp only [images, Crowd.pool, w4, tl', tk, ct', pA, Option.elim]
    · rfl
  cases fast
  swap
  · obtain ⟨clean, tr⟩ := short rfl
    obtain ⟨full, pt, sent⟩ := four' rfl
    rw [wa] at sent
    obtain ⟨ds', W', B⟩ := invM hG (briefed_carriedM hG) hz un
    obtain ⟨D', hD', hC₂, ct', tl', ln', un''⟩ := crowd_at hG W' h0 (th j₀ hj₀) rid hn
    obtain ⟨rp, on'⟩ := on ct' tl' ln' (hd ▸ (un'' _).1)
    have tk₂ := same W' hD'
    have pad := crowd_pads hG W' (mid_pads hG hz un) ready hC₂ (by rwa [vd, dt])
    rw [vd] at pad
    generalize Up.crowdOf z.1 no D' = C at *
    have st : Short.Starts C p.key d := ⟨hd ▸ (un'' _).1, by rw [hd, (un'' _).2]; simp [two], by rw [rp], S, K, dt.trans ht⟩
    have e1 : C.ts d = ts := by rw [Crowd.ts, rp]
    have e2 : C.msg d = msg := by rw [Crowd.msg, rp]
    have tl : tildes p ts = tildes (C.pool g p.key) ts := by funext w τ; simp only [tildes, on']
    have mem {j} (hj : j ∈ d.task.signers) : j ∈ (t.among t.signers).parties \ G.corrupt := by
      rw [dt] at hj; exact mem_sdiff.2 ⟨Task.mem_among hj (Task.keepers_old _ hj), disjoint_left.1 clean (Task.keepers_old _ hj)⟩
    have none' {sn : RoundSeen G} (hs : sn ∈ seen) (j) : namedIn sn j = 0 := by rw [namedIn, tr.1 sn hs j]; rfl
    let dep (j) : Vals := load.getLast?.elim 0 fun y => (y.messages j).sum
    have hub : BatchRecord.hub ⟨t, h, load, told⟩ = Short.hubOf t dep := by simp only [BatchRecord.hub, Task.after_plain h0]; rfl
    rw [hub] at pt
    obtain ⟨s₀, l', rfl, f₀, ⟨rfl, rfl, e⟩ | ⟨s₁, s₂, s₃, rfl, rfl, f₁, f₂, f₃⟩⟩ := path_short pt
    · refine absurd ?_ tk₂
      have fl := Short.first_live (m := fun j => (s₀.messages j).sum) hG W' B hC₂ st (dt ▸ h0) (dt ▸ clean) pad dep fun j hj => by
        obtain ⟨c, no', _, hn', ⟨-, a, ha, rfl, -⟩, sa, na, da, kp, -⟩ := sent j (mem hj)
        obtain ⟨y, h1, h2, h3⟩ := kp 0 s₀ rfl
        rw [none' List.mem_cons_self] at h3
        exact ⟨c, a, ha, sa, na.trans (numbered_eq sane hn' hn), da ▸ d.pre_cons _, y, _, h1, by rw [h2], h3⟩
      have sum : s₀.view.broadcast.sum = _ := tr.2 0 (by decide)
      simp only [SessionRecord.round, List.getD_cons_zero, f₀, Option.getD_some] at sum
      dsimp only at fl
      rw [e1, dt, ← on', show (C.pool g p.key).A = p.A from pA.symm, ← sum] at fl
      rw [Crowd.taken, show C.live g d p.key = [] by
        unfold Crowd.live Crowd.c Crowd.pick Crowd.mu; rw [e1, e2, ← fl, ct', ← pA, ← tl]; exact e]; rfl
    let d₄ : Transcript G := ⟨d.task, s₀.view.broadcast :: d.past⟩
    have ec : chOn g t p ts msg s₀.view.broadcast.sum = C.c' g d₄ p.key := by
      have r4 : C.rep d₄ 4 = s₀.view.broadcast := by have := st.under.rep_cons s₀.view.broadcast; rwa [st.three] at this
      have e := Crowd.rep_pre (C := C) (d.pre_cons s₀.view.broadcast) st.three.ge (by decide)
      funext τ
      rw [Crowd.c', Crowd.pick', ← Crowd.mu_congr g _ e, ← Crowd.ts_congr e, r4, Crowd.mu, e1, e2, ct', ← tl, ← pA]; rfl
    have el : liveOn g t p ts msg s₀.view.broadcast.sum = C.live' g d₄ p.key := by
      rw [Crowd.live', ← ec, ← Crowd.ts_pre (d.pre_cons _) st.three.ge, e1]; rfl
    rw [ec, el] at f₁ f₂ f₃
    have sums := And.intro (dt ▸ tr.2 0 (by decide)) (And.intro (dt ▸ tr.2 1 (by decide)) (dt ▸ tr.2 2 (by decide)))
    let b : Correct.FastPhase G := { SessionRecord.short ⟨⟨t, h, load, told⟩, runs, ts, msg, p, [s₀, s₁, s₂, s₃], true⟩ τ with no := no }
    have bd : b.d = d := vd
    obtain ⟨E, hE, hH⟩ := Short.sent_true (b := b) (dep := dep) (i := i) hG W' B hC₂ (bd ▸ st) (by rwa [bd, dt]) (by rwa [bd, dt]) (bd ▸ pad) (bd ▸ sums)
      (by
        simp only [bd, List.map_cons, List.map_nil]
        simp only [b, SessionRecord.short, SessionRecord.round, List.getD_cons_succ, List.getD_cons_zero, f₀, f₁, f₂, f₃, Option.getD_some, e1, dt, ← on']
        rw [show (C.pool g p.key).A = p.A from pA.symm, Short.hub_gv p.maskedKey (C.pool g p.key).maskedKey]
        simp only [d₄, dt])
      (fun j hj => by
        rw [bd, dt] at hj
        obtain ⟨sn, hs⟩ : ∃ sn, load.getLast? = some sn := ⟨_, List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_eq_add_one l3)⟩
        obtain ⟨no', hn', c, a, ha, h1, h2, h3, h4, -⟩ := dp j (mem_sdiff.2 ⟨Task.mem_among hj (mem_sdiff.1 hj).1, disjoint_left.1 clean (mem_sdiff.1 hj).1⟩) sn hs
        exact ⟨a, List.mem_of_getElem? ha, h1, h2.trans (numbered_eq sane hn' hn), h3, by simp only [dep, hs, h4, Option.elim]⟩)
      fun j hj => by
        obtain ⟨c, no', _, hn', ⟨-, a, ha, rfl, wt⟩, sa, na, da, kp, len⟩ := sent j (mem (bd ▸ hj))
        obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, a.log = [y₄, y₃, y₂, y₁] := by
          have := len rfl
          rcases e : a.log with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [e] at this <;> first | exact ⟨_, _, _, _, rfl⟩ | simp at this
        obtain ⟨_, a1, a2, a3⟩ := kp 0 s₀ rfl
        obtain ⟨_, b1, b2, b3⟩ := kp 1 s₁ rfl
        obtain ⟨_, c1, c2, c3⟩ := kp 2 s₂ rfl
        obtain ⟨_, d1, d2, d3⟩ := kp 3 s₃ rfl
        rw [lg] at a1 b1 c1 d1 d3
        cases a1; cases b1; cases c1; cases d1
        rw [none' (by simp)] at a3 b3 c3 d3
        simp only [bd]
        exact ⟨c, a, ha, wt rfl, sa, na.trans (numbered_eq sane hn' hn), da, _, _, _, _, _, _, _, lg, congrArg _ a2, congrArg _ b2, congrArg _ c2, congrArg _ d2,
          a3, b3, c3, da ▸ d3.imp_right fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, fun all => h3 ⟨by decide, fun _ e => by cases e; exact all⟩⟩⟩
    exact ⟨E, .inr ⟨b, rfl, ready, by rwa [bd, dt], hE, hH, bd ▸ sums⟩⟩
  obtain ⟨b, full, pt, stop, sent⟩ := six rfl
  rw [wa] at stop sent
  cases full
  · obtain ⟨no', C₀, hn', tr, inv⟩ := stop rfl un
    cases numbered_eq sane hn' hn
    obtain ⟨ds', W', -, hC₁⟩ := inv un
    obtain ⟨D', hD', hC₂, ct', tl', ln', un''⟩ := crowd_at hG W' h0 (th j₀ hj₀) rid hn
    obtain rfl : _ = C₀ := Option.some.inj (hC₂.symm.trans hC₁)
    obtain ⟨rp, on'⟩ := on ct' tl' ln' (hd ▸ (un'' _).1)
    exact absurd (none_taken hG ok (by rw [ht]; rfl) ct' io rp pA on' pt tr) (same W' hD')
  obtain ⟨s₀, s₁, s₂, l', f₁, c₂, rfl, fw, fw', -, cases⟩ := path_sign io pt
  rcases cases with ⟨-, e, -⟩ | ⟨s₃, s₄, l'', f₄, rfl, fb, fb', ⟨-, e, -⟩ | ⟨s₅, f₅, rfl, -, fz, fz'⟩⟩
  · cases e
  · cases e
  have one (j) (hj : j ∈ t.parties \ G.corrupt) : ∃ o, Correct.Phase.Sent { SessionRecord.phase ⟨⟨t, h, load, told⟩, runs, ts, msg, p, [s₀, s₁, s₂, s₃, s₄, s₅], false⟩ τ with
      no := no } z.2.1 j o := by
    obtain ⟨c, no', hn', -, a, ha, sa, own, da, hl⟩ := sent rfl j hj
    obtain ⟨wt, lg, -⟩ := hl _ rfl
    exact ⟨a.own.2, a, List.mem_of_getElem? ha, sa, Prod.ext (own.trans (numbered_eq sane hn' hn)) rfl, wt, by rw [da, vd]; rfl,
      by rw [da, vd]; rfl, _, _, _, _, _, _, lg, rfl, rfl, rfl⟩
  choose! E hE using one
  refine ⟨E, .inl ⟨ready, fun j hj => hE j (by rwa [vd, dt] at hj), ?_⟩⟩
  rw [vd, dt]
  simp only [SessionRecord.phase, SessionRecord.round, List.getD_cons_succ, List.getD_cons_zero, fw', fb', fz', Option.getD_some]
  exact ⟨fw, fb, fz⟩

theorem batches_le (ok : G.Ok) {w : World G} (hw : w.Sane Task.plan) :
    #(((w.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset) ≤ cnt 1 w := by
  let P : PrepRun G → Prop := fun b => b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = 1
  let T : Finset (SessionId G) := ((w.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset
  let S : Finset (PrepRun G) := (w.runs.filter fun b => decide (P b)).toFinset
  have sub : T.image some ⊆ S.image fun b => b.transcript.sid := by
    intro o ho
    obtain ⟨I, hI, rfl⟩ := mem_image.1 ho
    obtain ⟨hm, hk⟩ := List.mem_filter.1 (List.mem_toFinset.1 hI)
    obtain ⟨a, ha, hr, hκ⟩ := (hw.passed.2 I).1 hm
    obtain ⟨κ, hκ'⟩ := Option.isSome_iff_exists.1 hκ
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨h, hh⟩ := min_of_nonempty (honest_holder ok (hw.runs c a hc).task.1)
    obtain ⟨b, hb, -⟩ := passed G Task.plan w ok (planned G ok) hw a ha κ hκ' h
      (sdiff_subset_sdiff ((Task.holders_subset _).trans subset_union_left) (Subset.refl _) (mem_of_min hh))
    obtain ⟨hbr, hbs, -, hbd⟩ := mate_spec hb
    have hbt := mate_task hb
    refine mem_image.2 ⟨b, List.mem_toFinset.2 (List.mem_filter.2 ⟨hbr, decide_eq_true ⟨?_, ?_⟩⟩), hbd.trans hr⟩
    · show (b.transcript.task.holders \ G.corrupt).min = some b.party
      rw [hbt, hbs]; exact hh
    · rw [hbt]; revert hk; dsimp only; cases a.transcript.task <;> simp [Task.cap]
  calc #T = #(T.image some) := (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ #(S.image fun b => b.transcript.sid) := card_le_card sub
    _ ≤ #S := card_image_le
    _ ≤ (w.runs.filter fun b => decide (P b)).length := List.toFinset_card_le _
    _ = w.runs.countP fun b => decide (P b) := (List.countP_eq_length_filter ..).symm

theorem outs_support (ws : List (SessionRecord G)) : ∀ r ∈ (lawWith (step Task.plan (midMode g))
    (ws.mapM fun w => w.outcomes.via fun x => call (Move.online (.ora x))) z).support,
    r.2 = z ∧ ∀ w ∈ ws, ∃ l ∈ (fixed g w.outcomes).support, l ∈ r.1 := by
  induction ws with
  | nil => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, nofun⟩
  | cons w ws ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    erw [lawWith_bind] at hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e, hu⟩ := via_supportM _ u hu
    rw [e] at hr
    erw [lawWith_bind] at hr
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨(ih v hv).1, fun w' hw' => (List.mem_cons.1 hw').elim (fun e => ⟨u.1, e ▸ hu, List.mem_cons_self⟩) fun h =>
      let ⟨l, h1, h2⟩ := (ih v hv).2 w' h; ⟨l, h1, List.mem_cons_of_mem _ h2⟩⟩
theorem leaves_lifeT {x P} (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Leaves g x P (forgetCommands (firstBatches key K n p)) := by
  induction n with
  | zero => exact fun _ => .pure
  | succ n ih =>
    intro p
    rw [firstBatches, drop_bind, drop_hearS]
    refine (Leaves.hear _).bind fun a _ => ?_
    rcases p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact .pure
    · exact .pure
    simp only [drop_bind, drop_pure]
    exact (leaves_of_map (drop_batch _ _ _ _ _ ▸ Leaves.batch _ _ _ _ _)).bind fun _ _ => (ih _).bind fun _ _ => .pure
theorem lifeT_ruleL (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {m} {z : St (Mid G g)}, Reached z →
    Gives (midMode g) (forgetCommands (firstBatches key K n p)) m z fun y m' z' => AllKept y.2 m' z' := by
  induction n with
  | zero => exact fun _ => Gives.pure nofun
  | succ n ih =>
    intro p m z hz
    rw [firstBatches, drop_bind, drop_hearS]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steadyM.free hf hz
    rcases e : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -⟩ := Bound.pick_prefix e2
    obtain ⟨hWS, -⟩ := Bound.widen_between (ρ := key.committee) (p.pick key.committee a.search).1 hA
    rw [e] at hWS
    simp only [drop_bind, drop_pure]
    refine Gives.bind ((batch_ruleL hG hz₁ (hWS.subset List.mem_cons_self) key _ _).both reached_steadyM hz₁ fun y m₂ z₂ hz₂ h₂ => Gives.bind ?_)
    refine ((ih hz₂).and (gives_all fun w => gives_all fun hw => gives_all fun h1 => gives_all fun h2 =>
      (h₂ w hw h1 h2).carry hG hz₂ fun _ _ _ _ _ _ _ => leaves_lifeT key K n _)).mono fun r _ _ h =>
        Gives.pure fun w hw => (List.mem_append.1 hw).elim (h.2 w) (h.1 w)
theorem beside_kept (hG : G.Ok) (B : MoulinHelped.Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (midMode g)) (B.lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, Reached r.2 ∧ ∃ m, AllKept r.1.2 m r.2 := by
  intro r hr
  rw [besideT_drop] at hr
  erw [lawWith_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have start : Reached ((World.empty, GameState.init.2, false) : St (Mid G g)) := .refl
  have rule : Gives (midMode (G := G) g) (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a)))) {}
      (World.empty, GameState.init.2, false) fun y m' z' => Reached z' ∧ AllKept y.2.2 m' z' := by
    simp only [drop_bind, drop_hearS, drop_pure]
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    have hz := reached_steadyM.free hf start
    exact (lifeT_ruleL hG _ _ n hz).both reached_steadyM hz fun _ _ _ h h' => Gives.pure ⟨h, h'⟩
  exact (Wp.sound B rule B.first y hy).imp_right fun h => ⟨_, h⟩
/-- In the middle game each batch that commits is one of the network's, and its session's record agrees with the state of
the honest parties. -/
theorem linked : Linked := by
  intro G D msg n hG g r hr o z un ⟨home, many, each⟩
  have rep := reported hG D n g r hr un home
  rw [fixed_mid, network, Cheaters.withRecords] at hr
  erw [lawWith_bind] at hr
  obtain ⟨⟨⟨tale, ws⟩, z₁⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨hz, m, kept⟩ := beside_kept hG _ _ _ hy
  have few := cnt_network hG D n _ _ hy
  erw [lawWith_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e, outs⟩ := outs_support ws u hu
  obtain rfl : r = ((tale, ws, u.1.flatten), u.2) := (PMF.mem_support_pure_iff ..).1 hr
  dsimp only [o, z] at *
  rw [e] at un rep ⊢
  have sane := (midCore hG hz).1
  have k (w) (hw : w ∈ ws) := kept w hw (each w hw).2.2.1 (each w hw).2.2.2.1
  set T := ((z₁.1.committed.map (·.1)).filter fun I => I.1 matches .batch ..).toFinset
  have sub : (ws.map (·.batch.transcript.sid)).toFinset ⊆ T.image some := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨_, _, _, I, pa, -, -, -, ⟨no, hn⟩, -⟩ := k w hw
    refine mem_image.2 ⟨I, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_of_getElem? hn, ?_⟩), pa.rid.symm⟩
    obtain ⟨S, K, ht⟩ := pa.task
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 pa.rid
    simp [dOn, ht]
  have card : #(T.image some) = #T := card_image_of_injective _ (Option.some_injective _)
  have eq := eq_of_subset_of_card_le sub ((card ▸ (batches_le hG sane).trans few).trans many)
  refine ⟨(many.trans ((card_le_card sub).trans card.le)).trans ((List.toFinset_card_le _).trans ?_), fun w hw =>
    let ⟨l, h1, h2⟩ := outs w hw; ⟨l, h1, fun _ h => List.mem_flatten.2 ⟨l, h2, h⟩⟩, fun no I x hp hb => ?_⟩
  · rw [← List.countP_eq_length_filter, List.countP_map]; rfl
  have hn : Numbered I no z₁.1 := by rw [Numbered, List.getElem?_map, hp]; rfl
  have : some I ∈ (ws.map (·.batch.transcript.sid)).toFinset :=
    eq ▸ mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_of_getElem? hn, hb⟩))
  obtain ⟨w, hw, hI⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
  obtain ⟨e1, e2, -, e4, e5, τ, t1, t2, t3⟩ := each w hw
  obtain ⟨_, -, eI⟩ := Option.map_eq_some_iff.1 hI
  exact ⟨eI ▸ e4, w, hw, τ, t1, e1, e2, t2, t3, stands_of hG hz un (k w hw) e4 e5 (e2 ▸ rep) hI hn⟩
end MoulinHelped.Live
