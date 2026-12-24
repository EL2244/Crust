import MoulinHelped.Proof.KeyConsistency.AboveRevealPot
import MoulinHelped.Proof.KeyConsistency.AboveRevealSure
import MoulinHelped.Proof.Redraw.AfterRid
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}
namespace Key

theorem flow_one_echo (C : Crowd G) (i : Party G) (d : Transcript G) {ρ : ℕ} (ht : C.t = .keygen ρ) (h1 : C.at d = 1) :
    ∃ f k, (C.flow g i d).head g = .send f k ∧ f.echo = C.t.parties := by
  simp only [Crowd.flow, ht, h1]
  exact ⟨_, _, rfl, rfl⟩
theorem firstTag_of_mem {s : State G} {τ : Tag G} (hτ : τ ∈ s.tags) {I : SessionId G} (h : τ.2.1.sid = some I) :
    (s.firstTag I).isSome := by
  simp only [State.firstTag, Option.isSome_map]
  exact List.find?_isSome.2 ⟨τ, List.mem_reverse.2 hτ, by simp [h]⟩
theorem pending_at0 (ok : G.Ok) {s : State G} {C : Crowd G} {b : OnlineRun G} (hf : s.Fine g C b) {ρ : ℕ} (ht : C.t = .keygen ρ)
    (hok : C.t.Ok) {k} (hk : k ∈ b.wait) {I : SessionId G} (hr : b.transcript.sid = some I) (hn : s.firstTag I = none) :
    C.at b.transcript = 0 := by
  obtain ⟨hR, f, hfl, -, hecho⟩ := hf.wait k hk
  by_contra h0
  rcases Nat.lt_or_ge (C.at b.transcript) 2 with h1 | h2
  · have h1' : C.at b.transcript = 1 := by omega
    obtain ⟨f', k', hf', he⟩ := flow_one_echo (g := g) C b.party b.transcript ht h1'
    have ef : f = f' := by rw [hfl] at hf'; cases hf'; rfl
    have hs : b.party ∈ f.echo := by
      rw [ef, he]
      have := (hf.under.2.1)
      rw [Finset.mem_sdiff] at this
      rcases Finset.mem_union.1 this.1 with h | h
      · exact h
      · simp [ht, Task.receivers] at h
    obtain ⟨τ, hτ, -, hτd⟩ := hecho hs
    have := firstTag_of_mem hτ (by rw [hτd]; exact hr)
    rw [hn] at this; simp at this
  · obtain ⟨j, hj⟩ := honest_nonempty ok hok
    have hj' : j ∈ C.echo 1 \ G.corrupt := by
      simp only [Crowd.echo, ht]
      simpa [← ht] using hj
    obtain ⟨τ, hτ, -, hτd⟩ := hR.vouched 1 (by omega) j hj'
    have hlen : C.len + 1 ≤ b.transcript.past.length := by simp only [Crowd.at] at h2; omega
    have hrid : τ.2.1.sid = some I := by rw [hτd, rid_upto b.transcript (by omega) hlen, hr]
    have := firstTag_of_mem hτ hrid
    rw [hn] at this; simp at this
theorem kept_wait {w : World G} (sane : w.Sane Task.plan) {b : PrepRun G} (hb : b ∈ w.runs) (hk : b.result.isSome) :
    b.wait = none := by
  obtain ⟨c, -, f⟩ := Later.fine_of_mem sane.toTidy hb
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  rcases hw : b.wait with _ | k
  · rfl
  · obtain ⟨s, hs⟩ := f.wait k hw
    rw [(f.kept κ).1 hκ] at hs
    cases hs
theorem crowd_due {w : World G} {s : State G} {ds : List (Due G)} (hw : Well w g s ds) {n : ℕ} {C : Crowd G}
    (hC : C ∈ (w.crowds ds)[n]?) : ∃ (D : Due G) (y : SessionId G × (Party G → OutputShares)), ds[n]? = some D ∧ C.base = D.base.afterCommit ∧
      w.committed[n]? = some y ∧ D.base.sid = some y.1 ∧ w.Pays D := by
  have hC' := hC
  simp only [World.crowds, List.getElem?_mapIdx, Option.mem_def, Option.map_eq_some_iff] at hC'
  obtain ⟨D, hD, rfl⟩ := hC'
  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.1 hw.owes
  have hn : n < ds.length := (List.getElem?_eq_some_iff.1 hD).1
  have hn' : n < w.committed.length := hlen ▸ hn
  obtain ⟨hr, hp⟩ := hall n hn hn'
  have hb : ds.get ⟨n, hn⟩ = D := by simpa [List.get_eq_getElem] using (List.getElem?_eq_some_iff.1 hD).2
  rw [hb] at hr hp
  exact ⟨D, _, hD, rfl, by simp, hr, hp⟩
theorem step_first (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G)
    (a : ℕ → Omega) (h : z.Clauses g) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.2.2 = false → ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares),
      r.2.1.committed[no]? = some (I, v) → I.1 matches .keygen _ → ∀ d, r.2.2.1.firstTag I = some d →
        ∃ b ∈ r.2.1.runs, b.transcript.sid = some I ∧ b.result.isSome ∧ d.past.length = b.transcript.past.length + 1 := by
  intro r hr hrl no I v hp hmk d hd
  obtain ⟨ds, hw⟩ := h.well
  have sane := hw.sane
  have k := keeps G Task.plan ok (planned G ok)
  have mv := k.2.2 (later G g) _ x (z.plant a) r hr
  have sane_p : (z.plant a).1.Sane Task.plan := SW.sane_plant z a sane
  have sane_r : r.2.1.Sane Task.plan := k.2.1 x _ _ sane_p mv
  have gr : (z.plant a).1.Grows r.2.1 := grows_move ok (planned G ok) sane_p mv
  have tg := tags_step (g := g) x (z.plant a) r hr
  cases e0 : z.2.1.firstTag I with
  | some d0 =>
    have e1 : r.2.2.1.firstTag I = some d0 := firstTag_stays tg e0
    rw [hd, Option.some.injEq] at e1
    subst e1
    obtain ⟨τ, hτ, hτI⟩ : ∃ τ ∈ z.2.1.tags, τ.2.1.sid = some I := by
      simp only [State.firstTag, Option.map_eq_some_iff] at e0
      obtain ⟨τ, hτ, rfl⟩ := e0
      exact ⟨τ, List.mem_reverse.1 (List.mem_of_find?_eq_some hτ), by simpa using List.find?_some hτ⟩
    obtain ⟨no2, I2, v2, hp2, hr2⟩ := tags_passed hw τ hτ (SW.rid_task hτI ▸ make_of_matches hmk)
    rw [hτI, Option.some.injEq] at hr2
    subst hr2
    have hp2' : r.2.1.committed[no2]? = some (I, v2 + z.shift a no2) :=
      prefix_get gr.passed (by rw [passed_plant_get, hp2]; rfl)
    have eno : no = no2 := idx_unique sane_r.passed.1 hp hp2'
    subst eno
    obtain ⟨b, hb, hbr, hbk, hlen⟩ := h.first no I v2 hp2 hmk d e0
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨b', hb', -, -, -, -, -, -, -, hsame⟩ := gr.runs c b hc
    have := hsame (kept_wait sane hb hbk)
    subst this
    exact ⟨_, List.mem_of_getElem? hb', hbr, hbk, hlen⟩
  | none =>
    have hpz : (z.plant a).2.1.firstTag I = none := e0
    obtain ⟨τ, hτt, hτd, hτr⟩ : ∃ τ, r.2.2.1.tags = τ :: (z.plant a).2.1.tags ∧ τ.2.1 = d ∧ d.sid = some I := by
      rcases tg with e | ⟨τ, e⟩
      · have : r.2.2.1.firstTag I = (z.plant a).2.1.firstTag I := by simp only [State.firstTag, e]
        rw [this, hpz] at hd; simp at hd
      · rw [firstTag_cons e, hpz] at hd
        split_ifs at hd with hτ
        · simp only [Option.none_or, Option.some.injEq] at hd
          exact ⟨τ, e, hd, hd ▸ hτ⟩
        · simp at hd
    have hdt : I.1 = d.task := SW.rid_task hτr
    obtain ⟨ρ, hρ⟩ : ∃ ρ, I.1 = .keygen ρ := by revert hmk; cases I.1 <;> simp
    by_cases hx : ∃ y, x = .online y
    swap
    · exfalso
      obtain ⟨ht, -⟩ := early_step (g := g) World.ideal0 x (fun y e => hx ⟨y, e⟩) (z.plant a).1 (z.plant a).2 r hr
      rcases ht with e | ⟨τ', e, hb⟩
      · rw [e] at hτt; exact List.cons_ne_self _ _ hτt.symm
      · rw [e, List.cons.injEq] at hτt
        rw [hτt.1, hτd, ← hdt, hρ] at hb
        simp at hb
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := after_step_eq (g := g) World.ideal0 y (z.plant a).1 (z.plant a).2 r hr
    have hqt : q.2.tags = τ :: (z.plant a).2.1.tags := hτt
    have hl := leaves_fixed' g (answer_leaves y (z.plant a).2.1) q hq
    obtain ⟨D, ev, hD, hDt⟩ : ∃ (D : Transcript G) (ev : Party G × (Party G → MoulinMajority.Vals)), newDig (z.plant a).2.1 y = some D ∧
        q.2.tags = (ev.1, D, ev.2) :: (z.plant a).2.1.tags := by
      rcases hl with e | h'
      · rw [e] at hqt; exact absurd hqt.symm (List.cons_ne_self _ _)
      · exact h'
    rw [hqt, List.cons.injEq] at hDt
    have hdD : d = D := by rw [← hτd, hDt.1]
    subst hdD
    cases y with
    | ora _ => simp [newDig] at hD
    | look => simp [newDig] at hD
    | fastSign _ _ _ _ => simp [newDig] at hD
    | fastNext _ _ _ => simp [newDig] at hD
    | peek _ _ => simp [newDig] at hD
    | sign c ts msg =>
      exfalso
      simp only [newDig, Option.map_eq_some_iff] at hD
      obtain ⟨b, hb, rfl⟩ := hD
      have hb0 := hb
      rw [runs_plant, List.getElem?_map, Option.map_eq_some_iff] at hb0
      obtain ⟨bz, hbz, rfl⟩ := hb0
      by_cases hk' : ∃ pool, bz.result = some (some pool)
      · obtain ⟨pool, hpk⟩ := hk'
        obtain ⟨I', v', C, -, -, -, -, hf, hCt⟩ := run_crowd hw (List.mem_of_getElem? hbz)
        obtain ⟨-, -, -, S, key, K, hCb, -⟩ := hf.kept pool hpk
        have : I.1 = .batch S key K := by rw [hdt]; show bz.transcript.task = _; rw [← hCt, hCb]
        rw [hρ] at this; cases this
      · have := answer_wave_quiet (g := g) (z.plant a).2.1 c ts msg hb (fun pool h => hk' ⟨pool, h⟩) q hq
        rw [hqt] at this; exact List.cons_ne_self _ _ this
    | next c rr p =>
      simp only [newDig, Option.map_eq_some_iff] at hD
      obtain ⟨b, hb, rfl⟩ := hD
      have hb0 := hb
      rw [runs_plant, List.getElem?_map, Option.map_eq_some_iff] at hb0
      obtain ⟨bz, hbz, rfl⟩ := hb0
      obtain ⟨P, hP⟩ : ∃ P, ({ bz with own := (bz.own.1, bz.own.2 + z.shift a bz.own.1 bz.party) } : OnlineRun G).take
          (z.plant a).2.1.tags (fun _ => False) rr p = some (.inr P) := by
        by_contra hno
        have := answer_next_quiet (g := g) (z.plant a).2.1 c rr p (fun b' hb' P' h' => by
          rw [hb, Option.mem_def, Option.some.injEq] at hb'
          subst hb'
          exact hno ⟨P', h'⟩) q hq
        rw [hqt] at this; exact List.cons_ne_self _ _ this
      obtain ⟨kk, hkk, -, -⟩ := take_inr hP
      obtain ⟨I', v', C, hpI', hrid', hlen2, hC, hf, hCt⟩ := run_crowd hw (List.mem_of_getElem? hbz)
      replace hrid' := hrid' ⟨ρ, hdt.symm.trans hρ⟩
      have hDrid : (⟨bz.transcript.task, rr :: bz.transcript.past⟩ : Transcript G).sid = bz.transcript.sid := by
        obtain ⟨x0, l0, hxl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < bz.transcript.past.length))
        simp only [Transcript.sid, hxl, List.getLast?_cons_cons]
      have hII : I' = I := by
        have := hτr
        simp only at this
        rw [hDrid, hrid'] at this
        exact Option.some.inj this
      subst hII
      have ht : C.t = .keygen ρ := by rw [hCt, ← hρ, hdt]
      have hok : C.t.Ok := (hw.tidy.crowds.2 bz.own.1 C hC).2.1
      have hat := pending_at0 ok hf ht hok (k := kk) hkk hrid' e0
      have hU := hf.under.1
      have hlenC : bz.transcript.past.length = C.len := by
        have := hU.1; simp only [Crowd.at] at hat; omega
      obtain ⟨Dd, yy, hDd, hCb, hyy, hDr, hpay⟩ := crowd_due hw hC
      rw [Transcript.after_of_make ((congrArg Transcript.task hCb).symm.trans ht)] at hCb
      obtain ⟨bw, hbw, hbk⟩ := hw.entered bz (List.mem_of_getElem? hbz) Dd hDd
      have hseat : bz.party ∈ (Dd.base.task.parties ∪ Dd.base.task.receivers) \ G.corrupt := by
        have := hf.under.2.1; rw [show C.t = Dd.base.task from congrArg Transcript.task hCb] at this; exact this
      obtain ⟨b', hb', -, hlog, -⟩ := hpay.seats bz.party hseat
      have e' : b' = bw := Option.some.inj (hb'.symm.trans hbw)
      subst e'
      obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hbk
      obtain ⟨hbwm, -, hbws, hbwr⟩ := mate_spec hb'
      have mt := (Later.mate_under passed ok (planned G ok) sane hbwm hκ hbwm hbws rfl).2
      have hpass : yy = (I', v') := by rw [hpI'] at hyy; exact (Option.some.inj hyy).symm
      refine ⟨b', hbwm, ?_, hbk, ?_⟩
      · rw [hbwr, hDr, hpass]
      · have hl1 : b'.transcript.past.length = Dd.base.past.length + 1 := by rw [← mt.log, hlog]
        have hl2 : C.len = Dd.base.past.length + 1 := by simp only [Crowd.len, hCb]
        show (rr :: bz.transcript.past).length = _
        rw [List.length_cons, hlenC, hl2, hl1]
end Key
end MoulinHelped
