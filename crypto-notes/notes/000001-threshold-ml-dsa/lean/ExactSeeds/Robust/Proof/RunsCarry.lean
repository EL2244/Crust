import ExactSeeds.Robust.Proof.RunsFirst
/-! # A third batch that carries the kept part -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)
open Protocol (Marks)
open Turns
open ExactSeeds.Completes (Outcome expected)
open ExactSeeds.Proof.Runs (Wired)
open ExactSeeds.Proof.Loop (LowClear honest_marked)

variable {E : Scene} {x : Session E.Γ E.ρ} {st s : E.St}
/-- The batch that carries the kept part. -/
abbrev second (x : Session E.Γ E.ρ) : BatchReq E.Γ.N := ⟨x.prep, none, 0, 1, 0, [((0, 0), (2, 0))]⟩
/-- The request of the second run. -/
abbrev again (x : Session E.Γ E.ρ) : Request E.Γ := { x.request 1 1 with attempts := [(2, 0)] }
/-- All honest preparers have closed the first attempt and hold its kept part as free, and the online ones hold the gate as free. -/
structure Freed (x : Session E.Γ E.ρ) (s : E.St) : Prop where
  batches : ∃ p p', s.batches = [⟨first x 1, true, false, p⟩, ⟨gated x 1, true, false, p'⟩]
  count : s.count = 1
  clean : Clean s
  items : ∀ j ∈ x.prep \ E.C, (s.party j).hold .kept (0, 0) = .free ∧ (s.party j).joined 2 = none
  online : ∀ j ∈ x.O \ E.C, (s.party j).runs.length = 1 ∧ x.msg ∈ (s.party j).approves ∧ (s.party j).hold .gate (1, 0) = .free

theorem ends_close (sub : x.O ⊆ x.prep ∧ x.O ⊆ x.prep') (carry : E.Γ.carry = true) {w p p' o}
    (R : Ran (x.request 1 1) 0 (opened x 1 1 w p p') o s) (three : o.2.length = 3) :
    E.Ends (toAll E.Γ E.ρ E.C (x.prep \ x.O) (.closeAttempt · (0, 0))) s fun _ s' =>
      Freed x s' ∧ s'.values = w ∧ s'.given = s.given ∧ s'.signed = s.signed := by
  have other j (hj : j ∈ (x.prep \ x.O) \ E.C) : j ∈ (first x 1).prep \ E.C ∧
      s.party j = readyOn j 1 (gated x 1) (readyOn j 0 (first x 1) (blank x j)) := by
    simp only [mem_sdiff] at hj
    exact ⟨mem_sdiff.2 ⟨hj.1.1, hj.2⟩, (R.others j fun c => hj.1.2 (mem_sdiff.1 c).1).trans (opened_party j)⟩
  refine ends_mono (ends_put _ _ (fun _ p => p.close [(0, 0)]) fun j hj s' c _ => ?_) fun _ s' e => ?_
  · obtain ⟨hp, e⟩ := other j hj
    rw [← c]
    refine if_pos ?_
    rw [c, e, readyOn, readyOn, if_pos hp]
    split_ifs <;> simp [Local.verdict, joinedTo]
  subst e
  have online j (hj : j ∈ x.O \ E.C) : ∃ l, (E.putAll s ((x.prep \ x.O) \ E.C) fun _ p => p.close [(0, 0)]).party j =
      { (started (x.request 1 1) ((joinedTo 1 (gated x 1) ((joinedTo 0 (first x 1) (blank x j)).verdict 0 (first x 1) true)).verdict 1
        (gated x 1) true)).closeRun 0 ⟨x.request 1 1, o.2, true⟩ with refused := l } := by
    have hj' := mem_sdiff.1 hj
    rw [putAll_out (by simp [hj'.1]), R.closed three j hj, opened_party, readyOn, readyOn, if_pos (mem_sdiff.2 ⟨sub.1 hj'.1, hj'.2⟩),
      if_pos (mem_sdiff.2 ⟨sub.2 hj'.1, hj'.2⟩)]
    exact ⟨_, rfl⟩
  refine ⟨⟨⟨p, p', R.same.2.1⟩, R.same.2.2.1, R.clean, fun j hj => ?_, fun j hj => ?_⟩, R.same.1, rfl, rfl⟩
  · by_cases c : j ∈ x.O
    · obtain ⟨l, e⟩ := online j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩)
      rw [e]
      simp [Local.closeRun, Local.close, started, Local.verdict, joinedTo, Session.request, partsOf, newOf, blank, carry]
    · have hj' : j ∈ (x.prep \ x.O) \ E.C := by simp_all
      rw [putAll_in hj', (other j hj').2, readyOn, readyOn, if_pos hj]
      split_ifs <;> simp [Local.close, Local.verdict, joinedTo, partsOf, newOf, blank, carry]
  · obtain ⟨l, e⟩ := online j hj
    rw [e]
    exact ⟨rfl, approves_blank hj, by simp [Local.closeRun, Local.close, started, Local.verdict, joinedTo, Session.request, blank]⟩

theorem Freed.mayBatch (h : Freed x s) (F : Fits E.C E.cap E.s x 1 1) (hc : 2 ≤ E.cap) : MayBatch s (second x) 0 := by
  obtain ⟨p, p', e⟩ := h.batches
  have card := F.sets.1.trans (card_le_card F.sets.2.1)
  refine ⟨fun j hj => ⟨(mem_sdiff.1 hj).1, card, ?_, fun i => ?_⟩, card, by rw [h.count]; exact hc, fun _ _ => ⟨le_rfl, by simp⟩⟩
  · rw [e]; exact (h.items j hj).2
  · rw [e]
    cases i <;> simp [partsOf, newOf, (h.items j hj).1, State.preparers]
theorem Freed.ready (h : Freed x s) (F : Fits E.C E.cap E.s x 1 1) (w p) : Ready (again x) 1 (batched s (second x) w p) := by
  obtain ⟨p', p'', e⟩ := h.batches
  have sub {j} (hj : j ∈ x.O \ E.C) : j ∈ (second x).prep \ E.C := mem_sdiff.2 ⟨F.sets.2.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  refine ⟨online_of_fits F rfl, fun j hj => ?_, fun j hj => by rw [batched_party, readyOn, if_pos (sub hj)]; exact (h.online j hj).1,
    fun y hy => ⟨(0, 0), by simp_all [batched, partsOf]⟩, h.clean⟩
  unfold MayStart
  rw [batched_party, readyOn, if_pos (sub hj), e]
  refine ⟨(mem_sdiff.1 hj).1, F.sets.1, by simp, by simp, by simp [Session.request], ⟨by simp [Session.request], F.slots.ge⟩,
    ?_, ?_, ?_, F.admits, (h.online j hj).2.1⟩
  · simp [Local.verdict]
  · simp [Local.verdict, joinedTo, partsOf, Session.request, (h.online j hj).2.2]
  · simp [State.preparers, batched, e, Session.request, F.sets.2.1, F.sets.2.2]

/-- A run on one wired attempt and one gate gives the result of the steps on true values. -/
theorem output_one (M : Marks) (F : Fits E.C E.cap E.s x 1 1) {r : Request E.Γ} {a g : Name} (e : r.attempts = [a] ∧ r.gates = [g])
    (slot : r.gateSlot 0 = r.slot 0) {h : Held E.ρ} (w : Wired E.Γ.σ E.a.2 h a)
    (hg : ∀ p, 0 ≤ h.gate g p ∧ h.gate g p ≤ E.Γ.setting.B) :
    honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (h.nonce a) (h.gate g) = pure (output r h) := by
  rw [← output_eq (y := fun _ => h.nonce a) (m := fun _ => h.gate g) M F.short.2 (small_of_valid F.valid) (by simpa [e.1] using w)
    (by simp [e.1, Request.name]) (by simp [e.2]) (fun _ => hg), e.1, e.2]
  exact (inTurn_one (y := fun _ => h.nonce a) (m := fun _ => h.gate g) slot).symm
theorem three_iff (M : Marks) {r : Request E.Γ} {a : Name} (e : r.attempts = [a]) {h : Held E.ρ} (w : Wired E.Γ.σ E.a.2 h a) :
    r.unmarked [E.φ0 r h] = [] ↔ ¬ LowClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce a) := by
  have n : r.name 0 = a := by simp [Request.name, e]
  rw [← n, ← φ0_iff M (by simp [e]) (n ▸ w)]
  simp [Request.unmarked, e]

/-- What the coordinator does after the two first batches. -/
def afterFirst (x : Session E.Γ E.ρ) : Driver E.Γ E.ρ (Option Sig) := do
  let (o, v) ← run E.H E.Γ E.ρ E.C E.pk (x.request 1 1) 0
  if v.length = 3 then
    let _ ← toAll E.Γ E.ρ E.C (x.prep \ x.O) (.closeAttempt · (0, 0))
    batch E.Γ E.ρ E.C 2 (second x) x.z 0
    Prod.fst <$> run E.H E.Γ E.ρ E.C E.pk (again x) 1
  else pure o
theorem same_afterFirst (M : Marks) (F : Fits E.C E.cap E.s x 1 1) (carry : E.Γ.carry = true) (hc : 2 ≤ E.cap) (kp f m h p p')
    (S : Stocked x 1 kp f m h) :
    ((fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome)) <$> (afterFirst x).serve E.host
      (opened x 1 1 h p p')).Same (do
      let f' ← several 1 (nonce 2) 0
      (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu x.msg)
        (join (kp 0) (if LowClear E.H E.Γ.σ E.a.2 E.s (E.mu x.msg) (join (kp 0) (f 0)) then f 0 else f' 0))
        fun p => (m 0 p).val + x.named 0 p) := by
  obtain ⟨w, en⟩ := S.wired 0 one_pos
  have slot : x.gateSlot 0 = x.slot 0 := by simpa using F.slots.symm
  obtain ⟨⟨o, v⟩, s, e, R⟩ := ends_run (ready_request F h p p')
  have out := output_one M F (r := x.request 1 1) ⟨rfl, rfl⟩ slot w (S.gate 0 ▸ gate_range (F.named 0) (m 0))
  have given := fun y => (R.given y).trans (or_iff_right List.not_mem_nil)
  have only := fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil
  have signed := R.settles.new (0, 0) rfl (R.settled _ List.mem_cons_self)
  have three := R.three.trans (three_iff M (r := x.request 1 1) rfl w)
  erw [← R.out, en, S.gate] at out
  erw [en] at three
  rw [afterFirst, serve_seq, e, pure_bind]
  by_cases c : LowClear E.H E.Γ.σ E.a.2 E.s (E.mu x.msg) (join (kp 0) (f 0))
  · simp only [if_neg fun d => three.1 d c, if_pos c]
    erw [out]
    rw [serve_pure, map_pure, map_pure, outcome_eq given only signed]
    exact ((Prog.Same.of_eq (by simp only [several, each_succ, each_zero, map_bind, bind_assoc, map_pure, pure_bind]; rfl)).trans
      (.sample_const (nonce 2) _)).symm
  obtain rfl : o = none := Prog.ret.inj (out.symm.trans (honest_marked (fun d => c d.1) _))
  obtain ⟨_, s', e', free, ev, eg, es⟩ := ends_close F.sets.2 carry R (three.2 c)
  obtain ⟨q, q', eb⟩ := free.batches
  simp only [if_pos (three.2 c), if_neg c]
  rw [serve_seq, e', pure_bind]
  have e1 : s'.batches.length = 2 := by rw [eb]; rfl
  have := law_batch (z := x.z) (free.mayBatch F hc) (Prod.fst <$> run E.H E.Γ E.ρ E.C E.pk (again x) 1)
    (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome))
    fun _ f' _ => (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s
      (E.mu x.msg) (join (kp 0) (f' 0)) fun p => (m 0 p).val + x.named 0 p
  rw [e1, ev] at this
  refine (this fun k' f' m' ω' ζ' p => ?_).trans (.of_eq (by simp only [several, each_zero, map_pure, pure_bind]))
  set h' := laid E (second x) 2 0 h k' f' m' ω' ζ'
  obtain ⟨w', en'⟩ : Wired _ _ h' (2, 0) ∧ h'.nonce (2, 0) = _ :=
    wired_laid (y := (0, 0)) (j := 0) one_pos rfl (keptLaid_old (by simp) (S.kept 0).1)
  obtain ⟨⟨o, v'⟩, s'', e'', R'⟩ := ends_run (free.ready F h' p)
  have eg' : h'.gate (1, 0) = _ := S.gate 0
  have out' := output_one M F (r := again x) ⟨rfl, rfl⟩ slot w' (eg' ▸ gate_range (F.named 0) (m 0))
  erw [← R'.out, en', eg', show h'.kept (0, 0) = _ from (S.kept 0).2] at out'
  erw [serve_map, e'', out']
  simp only [map_pure]
  refine .of_eq (congrArg pure (outcome_eq (fun y => (R'.given y).trans (or_iff_right fun d => ?_)) (fun m hm => ?_)
    (R'.settles.more (es ▸ signed))))
  · simpa using (given y).1 (eg ▸ d)
  · exact (R'.settles.only m hm).elim (fun d => only m (es ▸ d)) id
end Runs

open Runs Common Robust.Completes ExactSeeds.Proof.Loop in
theorem carried_of (M : Protocol.Marks) : Robust.Completes.Carried := fun H Γ ρ C cap a s x F carry hc => by
  let E : Scene := ⟨H, Γ, ρ, C, cap, a, s⟩
  have := (same_first (E := E) F (afterFirst (E := E) x) _ _ (same_afterFirst (E := E) M F carry hc)).env_law Env.closed
  rw [expected_eq, carried_eq]
  unfold outcome play signCarried opening
  rw [← law_map]
  simp only [bind_assoc]
  refine Eq.trans this (ext_mean fun φ => ?_)
  change mean (LowerBounds.Exact.law _) φ = _
  simp only [law_bind, law_map, ← many.eq_1, many_succ, many_zero, mean_bind, mean_map, mean_pure, ExactSeeds.Proof.Loop.cons]
  rfl
end ExactSeeds.Robust.Proof
