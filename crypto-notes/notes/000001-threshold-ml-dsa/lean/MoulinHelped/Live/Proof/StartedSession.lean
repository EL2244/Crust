import MoulinHelped.Live.Proof.EntriesHeld
/-! # The entry of a batch at a session that has started

An attempt whose values are good under the pick on its digits is among the attempts that the true values accept. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.FirstBatch MoulinHelped.Correct
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {v : Phase G} {a : PrepRun G}

theorem ready_values (hG : G.Ok) {w : World G} {s : State G} (h : Reached (g := g) (w, s, false)) (whole : ¬ s.BrokenAt g)
    (H : v.Ready (w, s) (g (.a v.key.rho)) a) (mem : v.τ ∈ v.attempts) (told : v.told v.τ ≠ none) (pub : v.pub = pubOf w a.transcript v.told v.τ)
    {ds} (W : Well w g s ds) (at3 : ∀ C ∈ (w.crowds ds)[v.no]?, C.Under v.d ∧ C.at v.d = 3) :
    let A := g (.a v.key.rho)
    ∃ b x, batchAt (w, s, false) v.no = some b ∧ b.t = a.transcript.task ∧ b.key = v.key ∧ b.rest = restOf w a.transcript ∧
      (∀ τ, (b.vals τ).isSome = (v.told τ).isSome) ∧ b.vals v.τ = some x ∧ v.τ < 32 ∧ s.Consistent A v.key x.k ∧
      ∀ p, Up.Table.pick g b.t.row A (Up.Table.mu g (v.key.pk A) v.msg) (x.wt A) = some p → x.Good b.t.row A v.key p →
        ∀ C ∈ (w.crowds ds)[v.no]?, C.taken g v.d v.key ≠ [] := by
  intro A
  obtain ⟨D, κ, hD, -, dt, -, len, up⟩ := held_due hG W H
  obtain ⟨aft, S, K, ht⟩ := H.task
  obtain ⟨S', K', ta, -⟩ := Task.batch_of_after (aft.symm.trans ht)
  have P := pins_of W hD
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have hb : IsBatch D.base.task := ⟨_, _, _, bt.trans ta⟩
  have four := P.pays.long.2 hb.new
  have row : v.d.task.row = a.transcript.task.row := by rw [aft, Task.after_row]
  have hC : (w.crowds ds)[v.no]? = some (Up.crowdOf w v.no D) := by rw [Up.crowds_get, hD]; rfl
  have dt' : D.base.afterCommit.task = v.d.task := by rw [Transcript.after_t, ← up, aft]; rfl
  have ct : (Up.crowdOf w v.no D).t = v.d.task := dt'
  have ok' : v.d.task.Ok := ct ▸ W.tidy.ok hC
  have ho : (D.told v.τ).isSome := by rw [dt]; exact Option.isSome_iff_ne_none.2 told
  have lt : v.τ < 32 := (P.pays.told _ ho).trans_le (by rw [bt, ta]; exact (Fast.First.batch_tries (bt ▸ P.pays.ok) ta).1)
  have F := formed (τ := v.τ) hG h rfl P hb ho
  have at' := batchAt_eq (l := false) hG W.sane P hb
  obtain ⟨un, three⟩ := at3 _ hC
  have cr := W.tidy.crowds.2 v.no _ hC
  obtain ⟨k, wk, key⟩ : ∃ k, s.Consistent A v.key k ∧ (Up.crowdOf w v.no D).tot .key = keyAndGram a.transcript.task.row k := by
    obtain ⟨r, hr⟩ := H.reported
    obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ s.reports, x.2.keyNo = v.key.keyNo → s.Consistent (g (.a x.2.rho)) x.2 k := by_contra fun e => whole ⟨_, e⟩
    obtain ⟨rng, pass, im, c, c0, tg, hc⟩ : s.Consistent A v.key k := hk _ hr rfl
    refine ⟨k, ⟨rng, pass, im, c, c0, tg, hc⟩, ?_⟩
    have home : v.d.task.committee = v.key.committee := by rw [ht]; rfl
    have own (j) (hj : j ∈ v.d.task.parties \ G.corrupt) : (Up.crowdOf w v.no D).E j .key = curve v.d.task.f (fun m => cutL (2944, 1280) (c m)) (G.point j) := by
      have bt' : D.base.afterCommit.task = .batch S v.key K := dt'.trans ht
      have m := Up.share_mem (.inl ⟨K, bt'⟩) (by rw [dt']; exact (mem_sdiff.1 hj).1) ((W.keys _ D hD).1 j (by rw [dt']; exact hj))
      rw [Task.f, home, ← map_curve, ← mid_single hG h _ _ _ _ m (hc j (mem_sdiff.2 ⟨home ▸ ok'.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩))]
      show fill D.base.afterCommit.task j _ _ .key = _
      rw [bt']; simp only [fill, Function.update_self]; rfl
    rw [Crowd.tot, ct, ← curve_total hG ok' (by rw [ht]; rfl) (.name .key) own, cutL_apply, c0, ← row, ht]; rfl
  have ts : v.attempts = (Up.crowdOf w v.no D).ts v.d := ts_eq un three
  have msg : v.msg = (Up.crowdOf w v.no D).msg v.d := by rw [Phase.msg, head_eq un three]; rfl
  have word : (Up.crowdOf w v.no D).base.reply 4 = v.d.reply 4 := un.pre.reply (cr.2.2.2.1 (by rw [ct, ht]; rfl))
  have ctold : (Up.crowdOf w v.no D).told = v.told := dt
  generalize Up.crowdOf w v.no D = C at F ts msg word ct ctold at' key hC
  have e : pubOf w D.base D.told v.τ = v.pub := by rw [pub, ← up, (pubOf_upto (by omega)).1, dt]
  have xk : (Values.of C.tot v.pub v.τ).k = k := of_key wk.1 (fun i _ => by rw [key]) ..
  refine ⟨_, Values.of C.tot v.pub v.τ, at', bt, by simp only [Entry.key, Entry.of, bt, ta], by rw [Entry.of, ← up, (pubOf_upto (by omega)).2],
    fun τ => by simp [Entry.of, dt], ?_, lt, xk.symm ▸ wk, fun p hp good C' hC' => ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ho
    simp only [Entry.of, hy, Option.map_some, e]
  obtain rfl : C = C' := Option.some.inj (hC.symm.trans hC')
  rw [ts] at mem
  have dig : tildes (C.pool g v.key) (C.ts v.d) (C.w g v.d v.key) v.τ = some ((Values.of C.tot v.pub v.τ).wt A) := by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 told
    have img : (C.pool g v.key).on (C.ts v.d) v.τ = A.app v.pub.1 + v.pub.2 := by
      rw [← H.word]
      simp only [ReadyBatch.on, if_pos mem, Crowd.pool, ctold, hx, Option.map_some, Option.getD_some, word, ct]
      funext k; simp only [Phase.image, hx, Option.getD_some]
    rw [tildes, (idxOf?_get mem).1, Option.map_some, img]
    refine congrArg some (congrArg (enc' 14) (funext fun i => ?_))
    have lt : 1536 * (C.ts v.d).idxOf v.τ + i.val < 1536 * (C.ts v.d).length := by
      have := List.idxOf_lt_length_of_mem mem; have := i.2; nlinarith
    simp only [Crowd.w, cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show i.val < 1536 from i.2), nth_fin, imageOf,
      Values.of, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply]
    ring
  have hc' : C.c g v.d v.key v.τ = some p.c := by
    rw [Crowd.c, Crowd.pick, Ask.ans]
    simp only [if_pos lt, dig, Option.bind_some, Crowd.mu, ← msg, ct, row, ← bt]
    exact congrArg (Option.map (·.c)) hp
  obtain ⟨-, gr, hot⟩ := id F
  refine List.ne_nil_of_mem (taken_of_accepts (gr := gr) (List.mem_filter.2 ⟨mem, by simp [hc']⟩) hot ?_)
  have gv := of_gv (t := C.t) (by rw [ct, row, ← bt]; exact F) wk.1 (fun i _ => by rw [key, ct, row]) v.pub p.c
  have cell : (Values.of C.tot v.pub v.τ).cell = gr.val / 2 ^ 37 := (congrArg cellOf (funext hot)).trans (cellOf_hot gr)
  rw [hc', Option.getD_some]
  refine Eq.mpr (congrArg (Accepts C.t.row · gr) gv) ?_
  rw [Accepts, ← cell, ct, row, ← bt]
  exact good.1
end MoulinHelped.Live
